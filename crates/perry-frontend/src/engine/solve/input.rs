use super::{
    HashMap, Idx, LocalId, TemplateId, Ty, TypeTable,
    bindings::Event,
    body::{Branch, Summary},
    lexical::{Local, enclose, project_local},
    member::{Key, Port},
    property::{Property, Provenance},
};
use super::{arithmetic::Expression, body::Effect};
use crate::engine::{
    relation::{Place, Register},
    types::{Fields, Filter, TyKind},
};
use perry_contract::types::Integer;
use perry_hir::ir::{ArrayElement, CallArg, Expr, Stmt};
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
    pub(super) asynchronous: bool,
    pub(super) name: &'h str,
    width: Option<Integer>,
    params: &'h [Param],
    pub(super) body: &'h [Stmt],
}

impl<'h> ModuleIndex<'h> {
    pub(super) fn new(hir: &'h super::Bodies) -> Self {
        let init = Definition {
            asynchronous: false,
            name: "<init>",
            width: None,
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
                asynchronous: f.is_async,
                name: &f.name,
                width: self.source.integer(&f.return_type),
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

    pub(super) fn view(&self, id: TemplateId) -> &Definition<'h> {
        &self.bodies[id.index()]
    }
}

struct Input<'a, 'h> {
    ctx: &'a Context,
    types: &'a mut TypeTable,
    index: &'a mut ModuleIndex<'h>,
    body: Summary,
    locals: HashMap<LocalId, Local>,
    closures: HashMap<Register, TemplateId>,
    loops: usize,
    returns: Option<Integer>,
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
            returns: None,
        }
    }

    fn finish(mut self) -> Summary {
        let src = self.index.source.declarations();
        for (id, local) in self.locals {
            local.finish(&mut self.body, src, id);
        }
        self.body.bindings.sort_unstable_by_key(|b| b.slot);
        self.body
    }

    fn project(&mut self, view: Definition<'h>) -> Result<()> {
        self.body.asynchronous = view.asynchronous;
        self.returns = view.width;
        for p in view.params.iter().filter(|p| p.arguments_object.is_none()) {
            let at = self.body.register();
            let local = Local::resolve(&mut self.locals, &mut self.body, p.id);
            local.binding.record(Event::Declare {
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
            let v = if let Some(w) = self.index.source.integer(&p.ty) {
                local.width = Some(w);
                self.body.compute(Expression::Narrow(w, at))
            } else {
                at
            };
            local.store(&mut self.body, v);
        }
        if !self.block(view.body)? {
            let result = self.body.constant(Ty::VOID, Provenance::Scalar);
            self.body.effects.push(Effect::Copy(result, Place::Result));
        }
        Ok(())
    }

    fn local(&mut self, id: LocalId) -> &mut Local {
        Local::resolve(&mut self.locals, &mut self.body, id)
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
            Local::resolve(&mut self.locals, &mut self.body, id);
        }
        child.project(view)?;
        use crate::engine::types::FuncIdentity;
        let ty = child.types.func(if captures.is_empty() {
            FuncIdentity::Fresh(template)
        } else {
            FuncIdentity::Capturing(template)
        });
        let at = enclose(
            &mut self.body,
            &mut self.locals,
            &mut child.body,
            &child.locals,
            captures,
            ty,
            self.loops > 0,
        );
        self.closures.insert(at, template);
        let summary = child.finish();
        self.index.closures.insert(template, summary);
        Ok(at)
    }

    fn block(&mut self, stmts: &'h [Stmt]) -> Result<bool> {
        let mut head = None;
        let enter = self.body.effects.len();
        let mut previous = None;
        for stmt in stmts {
            let prior = previous.replace(stmt);
            let mut statement = stmt;
            let mut labels = 0;
            while let Stmt::Labeled { label, body } = statement {
                let name = self.types.intern_name(label);
                self.body.boundary(Branch::Label(name));
                labels += 1;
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
                    let local = Local::resolve(&mut self.locals, &mut self.body, *id);
                    let slot = local.declare(
                        self.index.source.declarations(),
                        *id,
                        &mut head,
                        *lexical,
                        self.loops > 0,
                    );
                    let target = self.types.intern_hir(self.ctx, ty, true);
                    local.width = self.index.source.integer(ty);
                    self.body.requests[slot as usize] = target;
                    let value = match init {
                        Some(e) => self.expecting(e, target, None)?,
                        None => self.body.constant(Ty::VOID, Provenance::Scalar),
                    };
                    let value = match self.local(*id).width {
                        Some(w) if init.is_some() => {
                            self.body.compute(Expression::Narrow(w, value))
                        }
                        _ => value,
                    };
                    let known = self.closures.get(&value).copied();
                    let repeated = self.loops > 0 && !*lexical;
                    let local = Local::resolve(&mut self.locals, &mut self.body, *id);
                    local.binding.record(Event::Declare {
                        value: init.is_some(),
                        repeated,
                    });
                    if !local.binding.initialized {
                        local.binding.window = perry_mir::capture::Reservation {
                            enter,
                            initialize: Some(self.body.effects.len()),
                        };
                    }
                    if !mutable {
                        local.target = known;
                    }
                    local.store(&mut self.body, value);
                }
                Stmt::Expr(e) => {
                    self.expr(e)?;
                }
                Stmt::Return(value, _) => {
                    let source = self.optional(value.as_ref())?;
                    let source = match self.returns {
                        Some(w) => self.body.compute(Expression::Narrow(w, source)),
                        None => source,
                    };
                    self.body.effects.push(Effect::Copy(source, Place::Result));
                    for _ in 0..labels {
                        self.body.boundary(Branch::End);
                    }
                    return Ok(true);
                }
                Stmt::Throw(value) => {
                    let source = self.expr(value)?;
                    self.body
                        .effects
                        .push(Effect::Copy(source, Place::Exception));
                    for _ in 0..labels {
                        self.body.boundary(Branch::End);
                    }
                    return Ok(true);
                }
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    let test = self.expr(condition)?;
                    self.body.boundary(Branch::If(test));
                    let a = self.block(then_branch)?;
                    self.body.boundary(Branch::Else);
                    let b = self.block(else_branch.as_deref().unwrap_or_default())?;
                    self.body.boundary(Branch::End);
                    if a && b && labels == 0 {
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
                    self.counted(
                        head.take().zip(prior),
                        condition.as_ref(),
                        body,
                        update.as_ref(),
                        false,
                    )?;
                }
                Stmt::While { condition, body } | Stmt::DoWhile { condition, body } => {
                    self.counted(
                        None,
                        Some(condition),
                        body,
                        None,
                        matches!(statement, Stmt::DoWhile { .. }),
                    )?;
                }
                Stmt::Continue | Stmt::Break | Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => {
                    let name = match statement {
                        Stmt::LabeledBreak(label) | Stmt::LabeledContinue(label) => {
                            Some(self.types.intern_name(label))
                        }
                        _ => None,
                    };
                    self.body.boundary(
                        if matches!(statement, Stmt::Continue | Stmt::LabeledContinue(_)) {
                            Branch::Continue(name)
                        } else {
                            Branch::Break(name)
                        },
                    );
                    if labels == 0 {
                        return Ok(true);
                    }
                }
                Stmt::PreallocateBoxes(_)
                | Stmt::PreallocateTdzBoxes(_)
                | Stmt::ReleaseBoxes(_) => {}
                _ => unimplemented!("project HIR control flow into a summary"),
            }
            for _ in 0..labels {
                self.body.boundary(Branch::End);
            }
        }
        Ok(false)
    }

    fn counted(
        &mut self,
        header: Option<(Register, &'h Stmt)>,
        condition: Option<&'h Expr>,
        body: &'h [Stmt],
        update: Option<&'h Expr>,
        post: bool,
    ) -> Result<()> {
        self.loops += 1;
        let head = header.map(|(slot, _)| slot);
        self.body.boundary(Branch::Loop(head));
        let mut counter = None;
        if !post && let Some(e) = condition {
            let at = self.expr(e)?;
            let bound = if let (Some((h, decl)), Some(step @ Expr::Update { id, .. })) =
                (header, update)
                && self.local(*id).counter(h, decl, e, step)
            {
                self.body.limit(self.types).map(|limit| (*id, limit))
            } else {
                None
            };
            self.body.boundary(Branch::Test(at));
            if let Some((id, limit)) = bound {
                counter = Some((id, limit, self.body.effects.len()));
                project_local(
                    &mut self.locals,
                    &mut self.body,
                    self.index.source.declarations(),
                    &Expr::LocalGet(id),
                    None,
                    None,
                );
            }
        }
        self.block(body)?;
        self.body.boundary(Branch::Advance(head));
        if let Some(e) = update {
            self.expecting(e, Ty::OPEN, head)?;
        }
        if let Some((id, limit, start)) = counter {
            self.locals[&id].seal(&mut self.body, start, limit);
        }
        if post && let Some(e) = condition {
            let at = self.expr(e)?;
            self.body.boundary(Branch::Test(at));
        }
        self.body.boundary(Branch::End);
        self.loops -= 1;
        Ok(())
    }

    fn optional(&mut self, e: Option<&'h Expr>) -> Result<Register> {
        match e {
            Some(e) => self.expr(e),
            None => Ok(self.body.constant(Ty::VOID, Provenance::Scalar)),
        }
    }

    fn expr(&mut self, e: &'h Expr) -> Result<Register> {
        self.expecting(e, Ty::OPEN, None)
    }

    fn expecting(&mut self, e: &'h Expr, target: Ty, head: Option<Register>) -> Result<Register> {
        let start = self.body.requests.len();
        let rhs = match e {
            Expr::LocalSet(id, value) => {
                let v = match &**value {
                    Expr::Call { args, .. } | Expr::RegionCall { args, .. }
                        if args.len() == 3
                            && perry_hir::tdz_check::checked_binding(value) == Some(*id) =>
                    {
                        let v = self.expr(&args[2])?;
                        let r = self.local(*id).binding.slot;
                        self.body.effects.push(Effect::CheckBinding(r));
                        v
                    }
                    _ => self.expr(value)?,
                };
                Some(match self.local(*id).width {
                    Some(w) => self.body.compute(Expression::Narrow(w, v)),
                    None => v,
                })
            }
            _ => None,
        };
        let reg = if let Some(reg) = project_local(
            &mut self.locals,
            &mut self.body,
            self.index.source.declarations(),
            e,
            rhs,
            head,
        ) {
            reg
        } else if let Some(reference) = perry_input::Reference::bind(e, |child| self.expr(child))? {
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

    fn elements(&mut self, e: &'h Expr) -> Result<Register> {
        let list = self.expr(e)?;
        Ok(self.body.iterate(list))
    }

    fn append(&mut self, list: Register, args: &[(Register, bool)]) -> Register {
        use perry_mir::site::Sequence;
        for &(value, spread) in args {
            let step = if spread {
                Sequence::Spread
            } else {
                Sequence::Append
            };
            self.body.sequence(list, Property::Element, step, value);
        }
        let length = self.types.intern_name("length");
        let out = self.body.register();
        self.body
            .member(list, Key::Fixed(Property::Field(length)), Port::Read(out));
        out
    }

    fn call(
        &mut self,
        callee: &'h Expr,
        args: impl ExactSizeIterator<Item = (&'h Expr, bool)>,
    ) -> Result<Register> {
        use perry_input::Method;
        if let Some(method) = perry_input::method(callee) {
            return match method {
                Method::Text(f, obj) => {
                    let r = self.expr(obj)?;
                    let mut params = [None; 2];
                    for (i, (arg, spread)) in args.enumerate() {
                        if spread {
                            unimplemented!("variadic text operation")
                        }
                        let x = self.expr(arg)?;
                        if let Some(slot) = params.get_mut(i) {
                            *slot = Some(x);
                        }
                    }
                    Ok(self
                        .body
                        .compute(Expression::Run(f, r, params[0], params[1])))
                }
                Method::Print(stream) => {
                    let mut inputs = Vec::with_capacity(args.len());
                    for (e, spread) in args {
                        if spread {
                            unimplemented!("variadic console output")
                        }
                        inputs.push(self.expr(e)?);
                    }
                    let message = if let Some((&head, tail)) = inputs.split_first() {
                        let mut text = self.body.compute(Expression::Inspect(head));
                        if !tail.is_empty() {
                            let space = self
                                .body
                                .constant(self.types.literal(self.ctx, " "), Provenance::Scalar);
                            for &next in tail {
                                text = self.body.compute(Expression::Binary(
                                    perry_hir::ir::BinaryOp::Add,
                                    text,
                                    space,
                                ));
                                let part = self.body.compute(Expression::Inspect(next));
                                text = self.body.compute(Expression::Binary(
                                    perry_hir::ir::BinaryOp::Add,
                                    text,
                                    part,
                                ));
                            }
                        }
                        text
                    } else {
                        self.body
                            .constant(self.types.literal(self.ctx, ""), Provenance::Scalar)
                    };
                    Ok(self.body.compute(Expression::Print(stream, message)))
                }
                Method::Push(object) => {
                    let list = self.expr(object)?;
                    let mut values = Vec::with_capacity(args.len());
                    for (e, spread) in args {
                        let x = if spread {
                            self.elements(e)?
                        } else {
                            self.expr(e)?
                        };
                        values.push((x, spread));
                    }
                    Ok(self.append(list, &values))
                }
            };
        }
        let mut arguments = Vec::with_capacity(args.len() + 1);
        let callee = match callee {
            Expr::FuncRef(id) => Some(
                self.index
                    .template_of_func(*id)
                    .ok_or_else(|| Diagnostic::internal("missing call template"))?,
            ),
            Expr::LocalGet(id) if self.local(*id).target.is_some() => {
                let dest = self.local(*id).target.unwrap();
                arguments.push(self.expr(callee)?);
                Some(dest)
            }
            _ => {
                arguments.push(self.expr(callee)?);
                None
            }
        };
        let mut spread = None;
        for (expr, expand) in args {
            let at = if expand {
                self.elements(expr)?
            } else {
                self.expr(expr)?
            };
            self.body.argument(&mut arguments, &mut spread, at, expand);
        }
        Ok(match callee {
            Some(target) => self.body.call(target, arguments, spread),
            None => self.body.callback(arguments, spread),
        })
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
        let ty = self.types.record_literal(&keys);
        let mut values = Vec::with_capacity(keys.len());
        let mut lookup = Fields::new();
        for (i, (field, (_, value))) in keys.iter().zip(fields).enumerate() {
            let key = field.name;
            let request = context
                .and_then(|p| self.types.find_field(&mut lookup, p, i, key, Filter::Any))
                .map_or(Ty::OPEN, |field| field.ty);
            values.push(self.expecting(value, request, None)?);
        }
        Ok(self.body.construct(ty, &keys, &values))
    }

    fn operand(&mut self, e: &'h Expr, target: Ty) -> Result<Register> {
        let ty = match e {
            Expr::Closure {
                params,
                body,
                captures,
                captures_this: false,
                captures_new_target: false,
                is_async,
                ..
            } => {
                return self.closure(
                    Definition {
                        asynchronous: *is_async,
                        name: "<closure>",
                        width: None,
                        params,
                        body,
                    },
                    captures,
                );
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
                    self.body.sequence(
                        list,
                        Property::item(i),
                        perry_mir::site::Sequence::Append,
                        value,
                    );
                }
                return Ok(list);
            }
            Expr::ArraySpread(items) => {
                let list = self.body.fresh(self.types.list_literal());
                let mut fixed = true;
                for (i, item) in items.iter().enumerate() {
                    let value = match item {
                        ArrayElement::Expr(e) => Some(self.expr(e)?),
                        ArrayElement::Hole => None,
                        ArrayElement::Spread(e) => {
                            fixed = false;
                            Some(self.elements(e)?)
                        }
                    };
                    let key = if fixed {
                        Property::item(i)
                    } else {
                        Property::Element
                    };
                    self.body.element(list, key, item, value);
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
                let object = project_local(
                    &mut self.locals,
                    &mut self.body,
                    self.index.source.declarations(),
                    &Expr::LocalGet(*array_id),
                    None,
                    None,
                )
                .expect("array binding");
                let spread = matches!(e, Expr::ArrayPushSpread { .. });
                let value = if spread {
                    self.elements(value)?
                } else {
                    self.expr(value)?
                };
                return Ok(self.append(object, &[(value, spread)]));
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                let test = self.expr(condition)?;
                let slot = self.body.register();
                self.body.boundary(Branch::If(test));
                let a = self.expecting(then_expr, target, None)?;
                self.body.effects.push(Effect::Copy(a, Place::Local(slot)));
                self.body.boundary(Branch::Else);
                let b = self.expecting(else_expr, target, None)?;
                self.body.effects.push(Effect::Copy(b, Place::Local(slot)));
                self.body.boundary(Branch::End);
                return Ok(slot);
            }
            Expr::Logical {
                op, left, right, ..
            } => {
                use perry_hir::ir::LogicalOp;
                let x = self.expr(left)?;
                let slot = self.body.register();
                self.body.effects.push(Effect::Copy(x, Place::Local(slot)));
                self.body.boundary(match op {
                    LogicalOp::Coalesce => Branch::Nullish(x),
                    _ => Branch::If(x),
                });
                if matches!(op, LogicalOp::Or) {
                    self.body.boundary(Branch::Else);
                }
                let y = self.expecting(right, target, None)?;
                self.body.effects.push(Effect::Copy(y, Place::Local(slot)));
                self.body.boundary(Branch::End);
                return Ok(slot);
            }
            Expr::Sequence(expressions) => {
                if let Some((last, prior)) = expressions.split_last() {
                    for e in prior {
                        if perry_hir::tdz_check::is_read_check(e)
                            && let Some(id) = perry_hir::tdz_check::checked_binding(e)
                        {
                            let r = self.local(id).binding.slot;
                            self.body.effects.push(Effect::CheckBinding(r));
                        } else {
                            self.expr(e)?;
                        }
                    }
                    return self.expecting(last, target, None);
                }
                Ty::VOID
            }
            Expr::Compare {
                op, left, right, ..
            } => {
                let x = self.expr(left)?;
                let y = self.expr(right)?;
                return Ok(self.body.compute(Expression::Compare(*op, x, y)));
            }
            Expr::Binary {
                op, left, right, ..
            } => {
                let x = self.expr(left)?;
                let y = self.expr(right)?;
                return Ok(self.body.compute(Expression::Binary(*op, x, y)));
            }
            Expr::Unary { op, operand } => {
                let x = self.expr(operand)?;
                return Ok(self.body.compute(Expression::Unary(*op, x)));
            }
            Expr::NumberCoerce(x)
            | Expr::BooleanCoerce(x)
            | Expr::StringCoerce(x)
            | Expr::TemplateStringCoerce(x)
            | Expr::BigIntCoerce(x)
            | Expr::TypeOf(x)
            | Expr::ParseFloat(x)
            | Expr::StringFromCharCode(x)
            | Expr::StringFromCodePoint(x) => {
                use perry_input::Routine::*;
                let operation = match e {
                    Expr::NumberCoerce(_) => Number,
                    Expr::BooleanCoerce(_) => Boolean,
                    Expr::StringCoerce(_) => String,
                    Expr::TemplateStringCoerce(_) => Template,
                    Expr::BigIntCoerce(_) => BigInt,
                    Expr::TypeOf(_) => TypeOf,
                    Expr::ParseFloat(_) => ParseFloat,
                    Expr::StringFromCharCode(_) => FromCharCode,
                    _ => FromCodePoint,
                };
                let x = self.expr(x)?;
                return Ok(self.body.compute(Expression::Run(operation, x, None, None)));
            }
            Expr::ParseInt { string, radix } => {
                let x = self.expr(string)?;
                let y = radix.as_deref().map(|e| self.expr(e)).transpose()?;
                return Ok(self.body.compute(Expression::Run(
                    perry_input::Routine::ParseInt,
                    x,
                    y,
                    None,
                )));
            }
            Expr::MathImul(left, right) => {
                let x = self.expr(left)?;
                let y = self.expr(right)?;
                return Ok(self.body.compute(Expression::Imul(x, y)));
            }
            Expr::MathMin(args) | Expr::MathMax(args) => {
                let min = matches!(e, Expr::MathMin(_));
                let op = if min {
                    perry_input::Math::MathMin
                } else {
                    perry_input::Math::MathMax
                };
                if args.is_empty() {
                    self.types.number_literal(if min {
                        f64::INFINITY
                    } else {
                        f64::NEG_INFINITY
                    })
                } else {
                    let mut values = Vec::with_capacity(args.len());
                    for arg in args {
                        values.push(self.expr(arg)?);
                    }
                    let mut r = self
                        .body
                        .compute(Expression::Unary(perry_hir::ir::UnaryOp::Pos, values[0]));
                    for &x in &values[1..] {
                        r = self.body.compute(Expression::Math(op, Some(r), Some(x)));
                    }
                    return Ok(r);
                }
            }
            Expr::DateNow => return Ok(self.body.compute(Expression::DateNow)),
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
            Expr::BigInt(digits) => {
                let key = crate::TypeName::new(self.ctx, digits.clone());
                return Ok(self.body.compute(Expression::Magnitude(key)));
            }
            _ => {
                if let Some((op, [x, y])) = perry_input::Math::project(e) {
                    let a = x.map(|v| self.expr(v)).transpose()?;
                    let b = y.map(|v| self.expr(v)).transpose()?;
                    return Ok(self.body.compute(Expression::Math(op, a, b)));
                }
                unimplemented!("project HIR operand into a summary")
            }
        };
        Ok(self.body.constant(ty, Provenance::Scalar))
    }
}
