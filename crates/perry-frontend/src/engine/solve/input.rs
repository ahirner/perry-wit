use super::body::Effect;
use super::{
    HashMap, Idx, LocalId, TemplateId, Ty, TypeTable,
    bindings::{Binding, Event, Exposure, Observer},
    body::Summary,
    member::{Key, Port},
    property::{Property, Provenance},
};
use crate::engine::{
    relation::{Place, Register},
    types::TyKind,
};
use perry_hir::ir::{ArrayElement, BinaryOp, CallArg, Expr, Stmt};
use perry_mir::capture::Scope;
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;

use perry_hir::{ir::Param, types::FuncId};

pub(super) struct ModuleIndex<'h> {
    source: &'h super::Bodies,
    closures: HashMap<TemplateId, Summary>,
    literals: perry_input::LiteralShapes<'h>,
    functions: HashMap<FuncId, (&'h perry_hir::ir::Function, Option<TemplateId>)>,
    bodies: Vec<Definition<'h>>,
}

#[derive(Clone, Copy)]
pub(super) struct Definition<'h> {
    #[cfg(test)]
    pub(super) name: &'h str,
    params: &'h [Param],
    pub(super) body: &'h [Stmt],
}

impl<'h> ModuleIndex<'h> {
    pub(super) fn new(hir: &'h super::Bodies) -> Self {
        let init = Definition {
            #[cfg(test)]
            name: "<init>",
            params: &[],
            body: &hir.init,
        };
        Self {
            source: hir,
            closures: HashMap::default(),
            bodies: vec![init],
            functions: hir.functions.iter().map(|f| (f.id, (f, None))).collect(),
            literals: perry_input::LiteralShapes::new(&hir.classes),
        }
    }

    pub(super) fn template_of_func(&mut self, id: FuncId) -> Option<TemplateId> {
        let (f, slot) = self.functions.get_mut(&id)?;
        Some(*slot.get_or_insert_with(|| {
            let id = TemplateId(u32::try_from(self.bodies.len()).expect("template limit"));
            self.bodies.push(Definition {
                #[cfg(test)]
                name: &f.name,
                params: &f.params,
                body: &f.body,
            });
            id
        }))
    }

    pub(super) fn next(
        &mut self,
        ctx: &Context,
        types: &mut TypeTable,
        compiled: usize,
    ) -> Result<Option<Summary>> {
        let Some(&view) = self.bodies.get(compiled) else {
            return Ok(None);
        };
        if let Some(summary) = self.closures.remove(&TemplateId(compiled as u32)) {
            return Ok(Some(summary));
        }
        let mut input = Input::new(ctx, types, self);
        input.project(view)?;
        Ok(Some(input.finish()))
    }

    #[cfg(test)]
    pub(super) fn pending(&self, i: usize) -> Option<Definition<'h>> {
        self.bodies.get(i).copied()
    }

    #[cfg(test)]
    pub(super) fn view(&self, id: TemplateId) -> &Definition<'h> {
        &self.bodies[id.index()]
    }
}

struct Local {
    binding: Binding,
    target: Option<TemplateId>,
    imported: bool,
}

struct Input<'a, 'h> {
    ctx: &'a Context,
    types: &'a mut TypeTable,
    index: &'a mut ModuleIndex<'h>,
    body: Summary,
    locals: HashMap<LocalId, Local>,
    closures: HashMap<Register, TemplateId>,
    loops: usize,
    returning: bool,
    branches: usize,
}

impl Local {
    fn new(body: &mut Summary) -> Self {
        Self {
            binding: Binding::new(body.register()),
            target: None,
            imported: false,
        }
    }
}

impl<'a, 'h> Input<'a, 'h> {
    fn new(ctx: &'a Context, types: &'a mut TypeTable, index: &'a mut ModuleIndex<'h>) -> Self {
        Self {
            ctx,
            types,
            index,
            body: Summary::default(),
            locals: HashMap::default(),
            closures: HashMap::default(),
            loops: 0,
            returning: false,
            branches: 0,
        }
    }

    fn finish(mut self) -> Summary {
        for (_id, local) in self.locals {
            #[cfg(test)]
            self.body.locals.insert(_id, local.binding.slot);
            if !local.binding.observers.is_empty() {
                self.body.bindings.push(local.binding);
            }
        }
        self.body.bindings.sort_unstable_by_key(|b| b.slot);
        self.body
    }

    fn project(&mut self, view: Definition<'h>) -> Result<()> {
        for p in view.params.iter().filter(|p| p.arguments_object.is_none()) {
            let at = self.local(p.id).binding.record(Event::Declare {
                value: true,
                repeated: false,
            });
            self.body.requests[at as usize] = self.types.intern_hir(self.ctx, &p.ty, true);
            if p.is_rest {
                let items = self.body.register();
                self.body.rest = Some(items);
                self.body
                    .effects
                    .push(Effect::Allocate(at, self.types.list_literal()));
                self.body
                    .member(at, Key::Fixed(Property::Element), Port::Write(items));
            } else {
                self.body.parameters.push(at);
            }
        }
        if !self.block(view.body)? {
            let result = self.body.constant(Ty::VOID, Provenance::Scalar);
            self.body.effects.push(Effect::Copy(result, Place::Result));
        }
        Ok(())
    }

    fn local(&mut self, id: LocalId) -> &mut Local {
        self.locals
            .entry(id)
            .or_insert_with(|| Local::new(&mut self.body))
    }

    fn access(&mut self, id: LocalId, event: Event) -> Register {
        let local = self.local(id);
        let at = local.binding.record(event);
        if matches!(event, Event::Read | Event::Update(_))
            && local.target.is_some()
            && !self.returning
        {
            self.body.exposure = Exposure::Unrestricted;
        }
        at
    }

    fn closure(&mut self, view: Definition<'h>, captures: &[LocalId]) -> Result<Register> {
        let template = TemplateId(u32::try_from(self.index.bodies.len()).expect("template limit"));
        self.index.bodies.push(view);
        let mut child = Input::new(self.ctx, self.types, self.index);
        let env = child.body.register();
        child.body.parameters.push(env);
        for &id in captures {
            let var = child.local(id);
            var.binding.record(Event::Declare {
                value: true,
                repeated: false,
            });
            var.imported = true;
        }
        child.project(view)?;
        use crate::engine::types::FuncIdentity;
        let ty = child.types.func(if captures.is_empty() {
            FuncIdentity::Fresh(template)
        } else {
            FuncIdentity::Capturing(template)
        });
        let allocation = u32::try_from(self.body.effects.len()).expect("effect limit");
        let at = self.body.fresh(ty);
        self.closures.insert(at, template);
        for &id in captures {
            let var = &child.locals[&id];
            let uses = var.binding.uses;
            let key = Key::Capture(super::LocalIdx(id));
            if uses.reads || uses.passes {
                child.body.member(env, key, Port::Read(var.binding.slot));
            }
            if uses.writes {
                child.body.member(env, key, Port::Write(var.binding.slot));
            }
            let local = self
                .locals
                .entry(id)
                .or_insert_with(|| Local::new(&mut self.body));
            self.body.member(at, key, Port::Write(local.binding.slot));
            if uses.writes {
                self.body.member(at, key, Port::Read(local.binding.slot));
            }
            local.binding.record(if local.imported {
                Event::Forward(uses)
            } else {
                Event::Observe(Observer { allocation, uses }, self.loops > 0)
            });
        }
        let summary = child.finish();
        self.index.closures.insert(template, summary);
        Ok(at)
    }

    fn block(&mut self, stmts: &'h [Stmt]) -> Result<bool> {
        let mut head = None;
        for stmt in stmts {
            let mut statement = stmt;
            while let Stmt::Labeled { body, .. } = statement {
                statement = body;
            }
            match statement {
                Stmt::Let {
                    id,
                    ty,
                    init,
                    mutable,
                    lexical,
                    ..
                } => {
                    let slot = self.local(*id).binding.slot;
                    let scope = match self.index.source.iteration(*id) {
                        Some(perry_input::Binding::PerIteration) => {
                            Scope::Iteration(*head.get_or_insert(slot))
                        }
                        Some(perry_input::Binding::Element) => Scope::Block,
                        None if self.loops > 0 && *lexical => Scope::Block,
                        None => Scope::Activation,
                    };
                    self.local(*id).binding.scope = scope;
                    let target = self.types.intern_hir(self.ctx, ty, true);
                    self.body.requests[slot as usize] = target;
                    let value = match init {
                        Some(e) => self.expecting(e, target)?,
                        None => self.body.constant(Ty::VOID, Provenance::Scalar),
                    };
                    let known = self.closures.get(&value).copied();
                    let repeated = self.loops > 0 && !*lexical;
                    let local = self.local(*id);
                    local.binding.record(Event::Declare {
                        value: init.is_some(),
                        repeated,
                    });
                    if !mutable {
                        local.target = known;
                    }
                    self.body
                        .effects
                        .push(Effect::Copy(value, Place::Local(slot)));
                }
                Stmt::Expr(e) => {
                    self.expr(e)?;
                }
                Stmt::Return(value, _) => {
                    self.returning = self.branches > 0
                        && self.loops == 0
                        && match value {
                            Some(Expr::LocalGet(_)) => true,
                            Some(Expr::Object(fields)) => {
                                fields.iter().all(|(_, v)| matches!(v, Expr::LocalGet(_)))
                            }
                            Some(Expr::New {
                                class_name,
                                args,
                                cap_args_appended: 0,
                                ..
                            }) => {
                                self.index.literals.fields(class_name, args.len()).is_some()
                                    && args.iter().all(|v| matches!(v, Expr::LocalGet(_)))
                            }
                            _ => false,
                        };
                    let source = self.optional(value.as_ref())?;
                    if self.returning {
                        self.body.exposure = match self.body.exposure {
                            Exposure::Internal => Exposure::Return(source),
                            _ => Exposure::Unrestricted,
                        };
                    }
                    self.returning = false;
                    self.body.effects.push(Effect::Copy(source, Place::Result));
                    return Ok(true);
                }
                Stmt::Throw(value) => {
                    let source = self.expr(value)?;
                    self.body
                        .effects
                        .push(Effect::Copy(source, Place::Exception));
                    return Ok(true);
                }
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    self.expr(condition)?;
                    self.branches += 1;
                    let a = self.block(then_branch)?;
                    let b = self.block(else_branch.as_deref().unwrap_or_default())?;
                    self.branches -= 1;
                    if a && b {
                        return Ok(true);
                    }
                }
                Stmt::For {
                    init,
                    condition,
                    update,
                    body,
                } => {
                    if let Some(s) = init {
                        self.block(core::slice::from_ref(s))?;
                    }
                    self.loops += 1;
                    if let Some(e) = condition {
                        self.expr(e)?;
                    }
                    self.block(body)?;
                    let current = head.take();
                    match update {
                        Some(Expr::Update { id, .. }) => {
                            self.update(*id, current);
                        }
                        Some(e) => {
                            self.expr(e)?;
                        }
                        None => {}
                    }
                    self.loops -= 1;
                }
                Stmt::Continue | Stmt::Break | Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => {
                    return Ok(true);
                }
                Stmt::PreallocateBoxes(_)
                | Stmt::PreallocateTdzBoxes(_)
                | Stmt::ReleaseBoxes(_) => {}
                _ => unimplemented!("project HIR control flow into a summary"),
            }
        }
        Ok(false)
    }

    fn optional(&mut self, e: Option<&'h Expr>) -> Result<Register> {
        match e {
            Some(e) => self.expr(e),
            None => Ok(self.body.constant(Ty::VOID, Provenance::Scalar)),
        }
    }

    fn expr(&mut self, e: &'h Expr) -> Result<Register> {
        self.expecting(e, Ty::OPEN)
    }

    fn expecting(&mut self, e: &'h Expr, target: Ty) -> Result<Register> {
        let start = self.body.requests.len();
        let reg =
            if let Some(reference) = perry_input::Reference::bind(e, |child| self.expr(child))? {
                self.body.project(reference, self.types)
            } else {
                self.operand(e, target)?
            };
        if target != Ty::OPEN
            && reg as usize >= start
            && self.body.requests[reg as usize] == Ty::OPEN
        {
            self.body.requests[reg as usize] = target;
        }
        Ok(reg)
    }

    fn read(&mut self, object: Register, key: Key<Register>) -> Register {
        let out = self.body.register();
        self.body.member(object, key, Port::Read(out));
        out
    }

    fn elements(&mut self, e: &'h Expr) -> Result<Register> {
        let list = self.expr(e)?;
        Ok(self.read(list, Key::Fixed(Property::Element)))
    }

    fn call(
        &mut self,
        callee: &'h Expr,
        args: impl ExactSizeIterator<Item = (&'h Expr, bool)>,
    ) -> Result<Register> {
        let mut arguments = Vec::with_capacity(args.len() + 1);
        let callee = match callee {
            Expr::FuncRef(id) => self
                .index
                .template_of_func(*id)
                .ok_or_else(|| Diagnostic::internal("missing call template"))?,
            Expr::LocalGet(id) if self.local(*id).target.is_some() => {
                let x = self.local(*id);
                arguments.push(x.binding.record(Event::Read));
                x.target.unwrap()
            }
            Expr::PropertyGet {
                object, property, ..
            } if property == "push" => {
                let list = self.expr(object)?;
                let key = Key::Fixed(Property::Element);
                for (e, spread) in args {
                    let x = if spread {
                        self.elements(e)?
                    } else {
                        self.expr(e)?
                    };
                    self.body.member(list, key, Port::Write(x));
                }
                return Ok(self.body.constant(Ty::NUMBER, Provenance::Scalar));
            }
            _ => unimplemented!("resolve indirect call targets"),
        };
        let mut spread = None;
        for (expr, expand) in args {
            let at = if expand {
                self.elements(expr)?
            } else {
                self.expr(expr)?
            };
            if expand || spread.is_some() {
                let tail = *spread.get_or_insert_with(|| self.body.register());
                self.body.effects.push(Effect::Copy(at, Place::Local(tail)));
            } else {
                arguments.push(at);
            }
        }
        Ok(self.body.call(callee, arguments, spread))
    }

    fn object<'n>(
        &mut self,
        target: Ty,
        fields: impl Iterator<Item = (&'n str, &'h Expr)> + Clone,
    ) -> Result<Register> {
        let context = match self.types.kind(target) {
            TyKind::Union(_) => {
                let writes = fields
                    .clone()
                    .map(|(name, e)| {
                        let ty = match e {
                            Expr::String(s) => self.types.literal(self.ctx, s.as_str()),
                            Expr::Bool(b) => self.types.boolean_literal(*b),
                            Expr::Number(n) => self.types.number_literal(*n),
                            Expr::Integer(n) => self.types.number_literal(*n as f64),
                            _ => Ty::BOTTOM,
                        };
                        (self.types.intern_name(name), ty)
                    })
                    .collect::<Vec<_>>();
                self.types.literal_context(target, &writes)
            }
            _ => self.types.literal_context(target, &[]),
        };
        let keys = fields
            .clone()
            .map(|(name, _)| self.types.property(name, Ty::BOTTOM, false))
            .collect::<Vec<_>>();
        let obj = self.body.fresh(self.types.record_literal(&keys));
        for (i, (field, (_, value))) in keys.iter().zip(fields).enumerate() {
            let key = field.name;
            let request = context
                .and_then(|p| self.types.matching_field(p, i, key))
                .map_or(Ty::OPEN, |(_, field)| field.ty);
            let src = self.expecting(value, request)?;
            self.body
                .member(obj, Key::Fixed(Property::Field(key)), Port::Write(src));
        }
        Ok(obj)
    }

    fn update(&mut self, id: LocalId, head: Option<Register>) -> Register {
        let dst = self.access(id, Event::Update(head));
        let number = self.body.constant(Ty::NUMBER, Provenance::Scalar);
        self.body
            .effects
            .push(Effect::Copy(number, Place::Local(dst)));
        number
    }

    fn operand(&mut self, e: &'h Expr, target: Ty) -> Result<Register> {
        let ty = match e {
            Expr::Closure {
                params,
                body,
                captures,
                captures_this: false,
                captures_new_target: false,
                ..
            } => {
                return self.closure(
                    Definition {
                        #[cfg(test)]
                        name: "<closure>",
                        params,
                        body,
                    },
                    captures,
                );
            }
            Expr::Update { id, .. } => return Ok(self.update(*id, None)),
            Expr::LocalGet(id) => return Ok(self.access(*id, Event::Read)),
            Expr::LocalSet(id, value) => {
                let dst = self.access(*id, Event::Assign);
                let src = self.expr(value)?;
                self.body.effects.push(Effect::Copy(src, Place::Local(dst)));
                return Ok(src);
            }
            Expr::Call { callee, args, .. } | Expr::RegionCall { callee, args } => {
                return self.call(callee, args.iter().map(|arg| (arg, false)));
            }
            Expr::CallSpread { callee, args, .. } => {
                return self.call(
                    callee,
                    args.iter().map(|arg| match arg {
                        CallArg::Expr(e) => (e, false),
                        CallArg::Spread(e) => (e, true),
                    }),
                );
            }
            Expr::Object(entries) => {
                return self.object(target, entries.iter().map(|(n, e)| (n.as_str(), e)));
            }
            Expr::New {
                class_name,
                args,
                cap_args_appended: 0,
                ..
            } => {
                if let Some(fields) = self.index.literals.fields(class_name, args.len()) {
                    return self.object(
                        target,
                        fields.iter().zip(args).map(|(f, e)| (f.name.as_str(), e)),
                    );
                }
                unimplemented!("project a constructor call")
            }
            Expr::Array(items, _) => {
                let list = self.body.fresh(self.types.list_literal());
                for (i, item) in items.iter().enumerate() {
                    let value = self.expr(item)?;
                    self.body
                        .member(list, Key::Fixed(Property::item(i)), Port::Write(value));
                }
                return Ok(list);
            }
            Expr::ArraySpread(items) => {
                let list = self.body.fresh(self.types.list_literal());
                let mut fixed = true;
                for (i, item) in items.iter().enumerate() {
                    let value = match item {
                        ArrayElement::Expr(e) => self.expr(e)?,
                        ArrayElement::Hole => self.body.constant(Ty::VOID, Provenance::Scalar),
                        ArrayElement::Spread(e) => {
                            fixed = false;
                            self.elements(e)?
                        }
                    };
                    let key = if fixed {
                        Property::item(i)
                    } else {
                        Property::Element
                    };
                    self.body.member(list, Key::Fixed(key), Port::Write(value));
                }
                return Ok(list);
            }
            Expr::ArrayPush {
                array_id,
                value,
                field_writeback: None,
            }
            | Expr::ArrayPushSpread {
                array_id,
                source: value,
            } => {
                let object = self.access(*array_id, Event::Read);
                let value = if matches!(e, Expr::ArrayPushSpread { .. }) {
                    self.elements(value)?
                } else {
                    self.expr(value)?
                };
                self.body
                    .member(object, Key::Fixed(Property::Element), Port::Write(value));
                Ty::NUMBER
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                self.expr(condition)?;
                let a = self.expr(then_expr)?;
                let b = self.expr(else_expr)?;
                let slot = self.body.register();
                self.body.effects.extend([
                    Effect::Copy(a, Place::Local(slot)),
                    Effect::Copy(b, Place::Local(slot)),
                ]);
                return Ok(slot);
            }
            Expr::Compare { left, right, .. } => {
                self.expr(left)?;
                self.expr(right)?;
                Ty::BOOLEAN
            }
            Expr::Binary {
                op: BinaryOp::Sub,
                left,
                right,
                ..
            } if matches!(**right, Expr::Integer(_) | Expr::Number(_)) => {
                self.expr(left)?;
                self.expr(right)?;
                Ty::NUMBER
            }
            Expr::Undefined => Ty::VOID,
            Expr::Null => Ty::NULL,
            Expr::String(name) => {
                let key = Property::Field(self.types.intern_name(name));
                let ty = self.types.literal(self.ctx, name.as_str());
                return Ok(self.body.constant(ty, Provenance::Key(key)));
            }
            Expr::Integer(n) => {
                let ty = self.types.number_literal(*n as f64);
                if let Ok(index) = u32::try_from(*n)
                    && index != u32::MAX
                {
                    return Ok(self
                        .body
                        .constant(ty, Provenance::Key(Property::Item(index))));
                }
                ty
            }
            Expr::Number(n) => self.types.number_literal(*n),
            Expr::Bool(b) => self.types.boolean_literal(*b),
            Expr::BigInt(_) => Ty::BIGINT,
            _ => unimplemented!("project HIR operand into a summary"),
        };
        Ok(self.body.constant(ty, Provenance::Scalar))
    }
}
