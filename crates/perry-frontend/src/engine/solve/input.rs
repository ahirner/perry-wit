pub(super) mod accessors;
mod classes;
mod generators;
mod iterators;
mod native;
mod primordials;
use classes::{Classes, Scope};

use super::{
    HashMap, Idx, LocalId, TemplateId, Ty, TypeTable,
    bindings::Event,
    body::{Address, Branch, Callee, Link, Summary},
    lexical::{Local, begin_loop, enclose, project_local},
    member::{Key, Port},
    property::{Property, Provenance, Value},
};
use super::{
    arithmetic::Expression,
    body::{Effect, Suspension},
};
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
    realm: bool,
    symbols: [bool; 2],
    errors: Vec<TemplateId>,
    globals: std::collections::BTreeMap<(Option<&'h str>, &'h str), TemplateId>,
    prepared: HashMap<TemplateId, Summary>,
    imports: HashMap<&'h str, (perry_input::wit::ImportedFunction<'h>, Option<TemplateId>)>,
    methods: HashMap<(crate::engine::types::NameId, perry_input::Invocation, usize), Callee>,
    literals: perry_input::LiteralShapes<'h>,
    classes: Classes<'h>,
    accessors: accessors::Accessors<'h>,
    functions: HashMap<FuncId, (&'h perry_hir::ir::Function, Option<TemplateId>)>,
    bodies: Vec<Definition<'h>>,
}

enum Enumeration {
    Headers,
    Entries,
    Values,
}

enum ModuleBinding {
    Prototypes,
    Global,
    Symbols(bool),
    Function(TemplateId),
}

#[derive(Clone, Copy)]
pub(super) struct Definition<'h> {
    scope: Scope<'h>,
    pub(super) asynchronous: bool,
    pub(super) name: &'h str,
    width: Option<Integer>,
    pub(super) params: &'h [Param],
    pub(super) body: &'h [Stmt],
}

impl<'h> ModuleIndex<'h> {
    pub(super) fn new(hir: &'h super::Bodies) -> Self {
        let init = Definition {
            scope: Scope::Function,
            asynchronous: hir.has_top_level_await,
            name: "<init>",
            width: None,
            params: &[],
            body: &hir.init,
        };
        let literals = perry_input::LiteralShapes::new(&hir.classes);
        Self {
            source: hir,
            realm: false,
            symbols: [false; 2],
            errors: Default::default(),
            globals: Default::default(),
            prepared: HashMap::default(),
            imports: HashMap::default(),
            methods: HashMap::default(),
            bodies: vec![init],
            functions: hir.functions.iter().map(|f| (f.id, (f, None))).collect(),
            literals,
            classes: Classes::new(&hir.classes),
            accessors: Default::default(),
        }
    }

    pub(super) fn bind(
        &mut self,
        declarations: impl Iterator<Item = (&'h str, perry_input::wit::ImportedFunction<'h>)>,
    ) {
        self.imports
            .extend(declarations.map(|(name, f)| (name, (f, None))));
    }

    fn import(
        &mut self,
        name: &str,
        ctx: &Context,
        types: &mut TypeTable,
    ) -> Result<Option<TemplateId>> {
        let Some(&(declaration, current)) = self.imports.get(name) else {
            return Ok(None);
        };
        if current.is_some() {
            return Ok(current);
        }
        let params = declaration
            .params
            .iter()
            .map(|&v| types.wit_type(ctx, v))
            .collect::<Vec<_>>();
        let contract = super::root::Contract {
            params: types.type_list(&params),
            result: declaration
                .result
                .map(|v| types.wit_type(ctx, v))
                .unwrap_or(Ty::VOID),
        };
        let mut body = Summary::default();
        if !body.import(types, contract, declaration.asynchronous) {
            return Err(Diagnostic::internal("import exceeds register limit"));
        }
        let id = self.prepare(declaration.binding, body);
        self.imports.get_mut(name).unwrap().1 = Some(id);
        Ok(Some(id))
    }

    fn prepared_method(&mut self, mut body: Summary, result: Register) -> TemplateId {
        body.effects.push(Effect::Copy(result, Place::Result));
        self.prepare("<method>", body)
    }
    fn prepare(&mut self, name: &'h str, body: Summary) -> TemplateId {
        let id = TemplateId(u32::try_from(self.bodies.len()).expect("template limit"));
        self.bodies.push(Definition {
            scope: Scope::Function,
            asynchronous: body.asynchronous,
            name,
            width: None,
            body: &[],
            params: &[],
        });
        self.prepared.insert(id, body);
        id
    }

    fn module_slot(&self, binding: ModuleBinding) -> Result<Address> {
        let n = self.source.declarations().len()
            + match binding {
                ModuleBinding::Prototypes => 0,
                ModuleBinding::Global => 1,
                ModuleBinding::Symbols(reg) => 2 + usize::from(reg),
                ModuleBinding::Function(id) => 4 + id.index(),
            };
        let id = u32::try_from(n).map_err(|_| Diagnostic::internal("too many module bindings"))?;
        Ok(Address::Module(id))
    }

    pub(super) fn initialize(&self, body: &mut Summary, types: &mut TypeTable) -> Result<()> {
        let old = body.effects.len();
        let publish = |body: &mut Summary, binding, at| -> Result<()> {
            let local = body.register();
            body.links.push(Link {
                address: self.module_slot(binding)?,
                local,
                read: false,
                write: true,
            });
            body.effects.push(Effect::Copy(at, Place::Local(local)));
            Ok(())
        };
        let realm = if self.realm {
            let registry = body.compute(Expression::Registry);
            publish(body, ModuleBinding::Prototypes, registry)?;
            let global = body.realm(types, registry);
            publish(body, ModuleBinding::Global, global)?;
            Some(global)
        } else {
            None
        };
        for registered in [false, true] {
            if self.symbols[usize::from(registered)] {
                let registry = body.compute(Expression::Registry);
                publish(body, ModuleBinding::Symbols(registered), registry)?;
            }
        }
        let mut classes = HashMap::default();
        let mut functions = HashMap::default();
        for (f, ty) in types.named_functions() {
            let at = body.fresh(ty);
            publish(body, ModuleBinding::Function(f), at)?;
            functions.insert(f, at);
            if let Scope::Factory(owner) = self.bodies[f.index()].scope {
                let prototype = body.compute(Expression::Run(
                    perry_input::Routine::DefineClass,
                    at,
                    None,
                    None,
                ));
                classes.insert(owner.id, (owner, at, prototype));
            }
        }
        if let Some(realm) = realm {
            use perry_input::Routine::{BuiltinPrototype, DefineMethod};
            self.install(body, types, realm, &functions);
            for id in &self.errors {
                let kind = self.bodies[id.index()].name;
                let name = body.scalar(types.literal(kind));
                let ctor = functions[id];
                let proto = body.compute(Expression::Run(BuiltinPrototype, name, None, None));
                for (target, key, value) in [
                    (proto, "constructor", ctor),
                    (ctor, "prototype", proto),
                    (ctor, "name", name),
                    (realm, kind, ctor),
                ] {
                    let key = body.scalar(types.literal(key));
                    body.compute(Expression::Run(
                        DefineMethod,
                        target,
                        Some(key),
                        Some(value),
                    ));
                }
            }
        }
        for &(owner, ctor, prototype) in classes.values() {
            for (host, methods) in [(prototype, &owner.methods), (ctor, &owner.static_methods)] {
                for f in methods {
                    let Some((_, Some(template))) = self.functions.get(&f.id) else {
                        continue;
                    };
                    let function = functions[template];
                    let name = body.scalar(types.literal(&f.name));
                    body.compute(Expression::Run(
                        perry_input::Routine::DefineMethod,
                        host,
                        Some(name),
                        Some(function),
                    ));
                }
            }
            if let Some((_, parent, base)) =
                self.classes.parent(owner).and_then(|p| classes.get(&p.id))
            {
                for (object, ancestor) in [(ctor, *parent), (prototype, *base)] {
                    body.compute(Expression::Run(
                        perry_input::Routine::LinkPrototype,
                        object,
                        Some(ancestor),
                        None,
                    ));
                }
            }
        }
        let prefix = body.effects.len() - old;
        if prefix == 0 {
            return Ok(());
        }
        let delta = u32::try_from(prefix)
            .map_err(|_| Diagnostic::internal("too many hoisted declarations"))?;
        body.effects.rotate_right(prefix);
        for b in &mut body.bindings {
            b.window.enter += prefix;
            if let Some(ref mut site) = b.window.initialize {
                *site += prefix;
            }
            for observer in &mut b.observers {
                observer.allocation = observer
                    .allocation
                    .checked_add(delta)
                    .ok_or_else(|| Diagnostic::internal("too many initializer operations"))?;
            }
        }
        Ok(())
    }

    fn script(&mut self, name: &str) -> Result<TemplateId> {
        self.source
            .script(name)
            .and_then(|id| self.template_of_func(id))
            .ok_or_else(|| Diagnostic::internal(format!("missing built-in {name}")))
    }

    fn builtin(&mut self, name: &str) -> Result<TemplateId> {
        let id = self.script(name)?;
        self.bodies[id.index()].scope = Scope::Builtin;
        if let Some(op) = perry_input::receiver_routine(name) {
            self.prepared.entry(id).or_insert_with(|| {
                let separator = (op == perry_input::Routine::Join).then_some(1);
                let arity = 1 + u32::from(separator.is_some());
                let mut body = Summary {
                    arity,
                    requests: vec![Ty::OPEN; arity as usize],
                    ..Default::default()
                };
                let result = body.compute(Expression::Run(op, 0, separator, None));
                body.effects.push(Effect::Copy(result, Place::Result));
                body
            });
        }
        Ok(id)
    }

    pub(super) fn template_of_func(&mut self, id: FuncId) -> Option<TemplateId> {
        let (f, slot) = self.functions.get_mut(&id)?;
        Some(*slot.get_or_insert_with(|| {
            let id = TemplateId(u32::try_from(self.bodies.len()).expect("template limit"));
            self.bodies.push(Definition {
                scope: Scope::function(&f.body, false),
                asynchronous: f.is_async,
                name: &f.name,
                width: self.source.integer(&f.return_type),
                params: &f.params,
                body: &f.body,
            });
            id
        }))
    }

    #[cfg(test)]
    pub(super) fn pending(&self, i: usize) -> Option<Definition<'h>> {
        self.bodies.get(i).copied()
    }

    pub(super) fn view(&self, id: TemplateId) -> &Definition<'h> {
        &self.bodies[id.index()]
    }
}

pub(super) fn summary(
    index: &mut ModuleIndex<'_>,
    ctx: &Context,
    types: &mut TypeTable,
    compiled: usize,
) -> Result<Option<Summary>> {
    let Some(&view) = index.bodies.get(compiled) else {
        return Ok(None);
    };
    if let Some(summary) = index.prepared.remove(&TemplateId(compiled as u32)) {
        return Ok(Some(summary));
    }
    let mut input = Input::new(ctx, types, index);
    if let Scope::Factory(owner) = view.scope {
        input.factory(owner)?;
    } else {
        input.project(view, None)?;
    }
    Ok(Some(input.finish()))
}

struct Input<'a, 'h> {
    ctx: &'a Context,
    types: &'a mut TypeTable,
    index: &'a mut ModuleIndex<'h>,
    body: Summary,
    locals: HashMap<LocalId, Local>,
    records: perry_input::IteratorRecords,
    loops: usize,
    iterators: Vec<(Register, Register)>,
    handler: Option<Register>,
    returns: Option<Integer>,
    scope: Scope<'h>,
}

impl<'a, 'h> Input<'a, 'h> {
    fn new(ctx: &'a Context, types: &'a mut TypeTable, index: &'a mut ModuleIndex<'h>) -> Self {
        Self {
            ctx,
            types,
            index,
            body: Summary::default(),
            locals: HashMap::default(),
            records: perry_input::IteratorRecords::default(),
            loops: 0,
            iterators: Vec::new(),
            handler: None,
            returns: None,
            scope: Scope::Function,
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

    fn signature(&mut self, n: usize, rest: bool) {
        let count = n - usize::from(rest);
        self.body.arity = u32::try_from(count).expect("too many formal arguments");
        self.body.requests.resize(count, Ty::OPEN);
        if rest {
            let at = self.body.register();
            let items = self.body.register();
            self.body.rest = Some(items);
            self.body
                .effects
                .push(Effect::Allocate(at, self.types.list_literal()));
            self.body
                .member(at, Key::Fixed(Property::Element), Port::Write(items));
        }
        self.body.entry = self.body.effects.len();
    }

    fn parameters(&mut self, view: Definition<'h>, captures: Option<&[LocalId]>) {
        self.body.asynchronous = view.asynchronous;
        self.returns = view.width;
        self.scope = view.scope;
        let params = view.params.iter().filter(|p| p.arguments_object.is_none());
        self.body.receives_this = matches!(view.scope, Scope::Callback(_) | Scope::IteratorNext);
        let mut next = u32::from(view.scope.has_receiver())
            + u32::from(captures.is_some_and(|xs| !xs.is_empty()));
        let rest =
            !matches!(view.scope, Scope::Constructor(..)) && params.clone().any(|p| p.is_rest);
        let raw = view.params.iter().find(|p| p.arguments_object.is_some());
        if let Some(args) = raw {
            self.signature(next as usize + 1, true);
            let local = Local::resolve(&mut self.locals, &mut self.body, args.id);
            local.binding.record(Event::Declare {
                value: true,
                repeated: false,
            });
            let object = self.body.compute(Expression::Service(
                perry_mir::Intrinsic::JsonArguments,
                super::arithmetic::Operands::One([next]),
                super::arithmetic::Yield::Fixed(Ty::DYNAMIC),
            ));
            local.store(&mut self.body, object);
        } else {
            self.signature(params.clone().count() + next as usize, rest);
        }
        for &id in captures.unwrap_or_default() {
            if matches!(view.scope,Scope::Resume{sent,..} if id==sent) {
                continue;
            }
            let var = self.local(id);
            var.binding.record(Event::Declare {
                value: true,
                repeated: false,
            });
            var.imported = true;
        }
        let offset = next;
        for p in params {
            let at = if raw.is_some() {
                let i = next - offset;
                if p.is_rest {
                    let result = self.body.fresh(self.types.list_literal());
                    let min = self.body.scalar(self.types.number_literal(i as f64));
                    let value = self.body.iterate(offset, perry_mir::site::Extent::Snapshot);
                    let pos = self.body.compute(Expression::Position);
                    let keep = self.body.compute(Expression::Compare(
                        perry_hir::ir::CompareOp::Ge,
                        pos,
                        min,
                    ));
                    self.body.boundary(Branch::If(keep));
                    self.body.sequence(
                        result,
                        Property::Element,
                        perry_mir::site::Sequence::Append,
                        value,
                    );
                    self.body.boundary(Branch::End);
                    self.body.boundary(Branch::End);
                    result
                } else {
                    let value = self.body.register();
                    self.body.member(
                        offset,
                        Key::Fixed(Property::item(i as usize)),
                        Port::Read(value),
                    );
                    value
                }
            } else {
                next
            };
            next += 1;
            let local = Local::resolve(&mut self.locals, &mut self.body, p.id);
            local.binding.record(Event::Declare {
                value: true,
                repeated: false,
            });
            self.body.requests[at as usize] = self.types.intern_hir(self.ctx, &p.ty, true);
            local.width = self.index.source.integer(&p.ty);
            let v = narrow(&mut self.body, local.width, at);
            local.store(&mut self.body, v);
        }
    }

    fn project(&mut self, view: Definition<'h>, captures: Option<&[LocalId]>) -> Result<()> {
        self.parameters(view, captures);
        if let Scope::Resume { sent, .. } = view.scope {
            self.send_generator_value(view, sent)?;
        }
        if !self.block(view.body)? {
            let result = match self.scope {
                Scope::Constructor(_, receiver) => receiver,
                _ => self.body.scalar(Ty::VOID),
            };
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
        for &id in captures {
            Local::resolve(&mut self.locals, &mut self.body, id);
        }
        child.project(view, Some(captures))?;
        use crate::engine::types::FuncIdentity;
        let ty = child.types.func(if captures.is_empty() {
            FuncIdentity::Fresh(template)
        } else {
            FuncIdentity::Capturing(template)
        });
        let at = if captures.is_empty() {
            self.body.fresh(ty)
        } else {
            enclose(
                &mut self.body,
                &mut self.locals,
                &mut child.body,
                &child.locals,
                // The private ABI reserves controls even when a particular frame
                // never observes them. Only live controls need physical storage.
                captures.iter().copied().filter(|id| {
                    let local = &child.locals[id];
                    !matches!(view.scope, Scope::Resume { .. })
                        || (local.imported && local.binding.uses != Default::default())
                }),
                ty,
                self.loops > 0,
            )
        };
        let summary = child.finish();
        self.index.prepared.insert(template, summary);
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
            let mut terminal = false;
            match statement {
                Stmt::Let {
                    id,
                    ty,
                    init,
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
                    let width = local.width;
                    let value = match init {
                        Some(e) if let Some(active) = self.records.declare(*id, e) => {
                            self.literal(&Expr::Bool(active))?
                        }
                        Some(e) => {
                            let reg = self.expecting(e, target, None)?;
                            narrow(&mut self.body, width, reg)
                        }
                        None => self.body.scalar(Ty::VOID),
                    };
                    let repeated = self.loops > 0 && !*lexical;
                    let local = Local::resolve(&mut self.locals, &mut self.body, *id);
                    if local.imported {
                        local.binding.record(Event::Assign);
                    } else {
                        local.binding.record(Event::Declare {
                            value: init.is_some(),
                            repeated,
                        });
                    }
                    if !local.binding.initialized {
                        local.binding.window = perry_mir::capture::Reservation {
                            enter,
                            initialize: Some(self.body.effects.len()),
                        };
                    }
                    local.store(&mut self.body, value);
                }
                Stmt::Expr(e) => {
                    self.expr(e)?;
                }
                Stmt::Return(value, _) => {
                    let source = match self.scope {
                        Scope::Resume { step, .. } => {
                            self.iteration_result(step, prior, value.as_ref())?
                        }
                        Scope::Constructor(class, receiver) => {
                            self.constructor_result(class, receiver, value.as_ref())?
                        }
                        _ => self.optional(value.as_ref())?,
                    };
                    let source = if self.body.asynchronous {
                        self.body.resume(source, Suspension::Forward)
                    } else {
                        source
                    };
                    self.close_on_return()?;
                    let source = narrow(&mut self.body, self.returns, source);
                    self.body.effects.push(Effect::Copy(source, Place::Result));
                    terminal = true;
                }
                Stmt::Throw(value) => {
                    let source = self.expr(value)?;
                    self.body
                        .effects
                        .push(Effect::Copy(source, Place::Exception(self.handler)));
                    terminal = true;
                }
                Stmt::Try {
                    body,
                    catch: Some(catch),
                    finally: None,
                    ..
                } => {
                    let r = self.body.register();
                    self.index.realm |= catch.param.is_some();
                    self.body.boundary(Branch::Protect(r));
                    let enclosing = self.handler.replace(r);
                    let completed = self.block(body)?;
                    self.handler = enclosing;
                    self.body.boundary(Branch::Catch);
                    if let Some((id, _)) = &catch.param {
                        let local = Local::resolve(&mut self.locals, &mut self.body, *id);
                        local.binding.record(Event::Declare {
                            value: true,
                            repeated: self.loops > 0,
                        });
                        local.store(&mut self.body, r);
                    }
                    let handled = self.block(&catch.body)?;
                    self.body.boundary(Branch::End);
                    terminal = completed && handled;
                }
                Stmt::Switch {
                    discriminant,
                    cases,
                    ..
                } => {
                    let subject = self.expr(discriminant)?;
                    self.body.boundary(Branch::Switch(cases.len() as u32));
                    let mut otherwise = None;
                    for (i, c) in cases.iter().enumerate() {
                        if let Some(test) = &c.test {
                            let key = self.expr(test)?;
                            let equal = self.body.compute(Expression::Compare(
                                perry_hir::ir::CompareOp::Eq,
                                subject,
                                key,
                            ));
                            self.body.boundary(Branch::Select(i as u32, Some(equal)));
                        } else {
                            otherwise = Some(i as u32);
                        }
                    }
                    self.body.boundary(
                        otherwise.map_or(Branch::Break(None), |i| Branch::Select(i, None)),
                    );
                    for (i, c) in cases.iter().enumerate() {
                        self.body.boundary(Branch::Case(i as u32));
                        self.block(&c.body)?;
                    }
                    self.body.boundary(Branch::End);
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
                    terminal = a && b && labels == 0;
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
                        init.as_deref(),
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
                        None,
                        Some(condition),
                        body,
                        None,
                        matches!(statement, Stmt::DoWhile { .. }),
                    )?;
                }
                Stmt::Continue | Stmt::Break | Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => {
                    let edge = match statement {
                        Stmt::LabeledBreak(s) => Branch::Break(Some(self.types.intern_name(s))),
                        Stmt::LabeledContinue(s) => {
                            Branch::Continue(Some(self.types.intern_name(s)))
                        }
                        Stmt::Break => Branch::Break(None),
                        _ => Branch::Continue(None),
                    };
                    self.body.boundary(edge);
                    terminal = labels == 0;
                }
                Stmt::PreallocateBoxes(_)
                | Stmt::PreallocateTdzBoxes(_)
                | Stmt::ReleaseBoxes(_) => {}
                _ => unimplemented!("project HIR control flow into a summary"),
            }
            for _ in 0..labels {
                self.body.boundary(Branch::End);
            }
            if terminal {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn counted(
        &mut self,
        init: Option<&'h Stmt>,
        header: Option<(Register, &'h Stmt)>,
        condition: Option<&'h Expr>,
        body: &'h [Stmt],
        update: Option<&'h Expr>,
        post: bool,
    ) -> Result<()> {
        if self.iterates_protocol()
            && let Some(Stmt::Let { id, .. }) = init
            && let Some(Some(decl)) = self.index.source.declarations().get(*id as usize)
            && matches!(decl.kind, Some(perry_input::Binding::Element))
        {
            return self.protocol_loop(*id, body);
        }
        self.loops += 1;
        let head = header.map(|(slot, _)| slot);
        begin_loop(
            &mut self.body,
            self.index.source.declarations(),
            init,
            &mut self.locals,
            head,
        );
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
                self.access(&Expr::LocalGet(id), None, None);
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
            None => Ok(self.body.scalar(Ty::VOID)),
        }
    }

    fn access(
        &mut self,
        e: &Expr,
        rhs: Option<Register>,
        head: Option<Register>,
    ) -> Option<Register> {
        project_local(
            &mut self.locals,
            &mut self.body,
            self.index.source.declarations(),
            e,
            rhs,
            head,
        )
    }

    fn expr(&mut self, e: &'h Expr) -> Result<Register> {
        self.expecting(e, Ty::OPEN, None)
    }

    fn expecting(&mut self, e: &'h Expr, target: Ty, head: Option<Register>) -> Result<Register> {
        Ok(self.reference(e, target, head)?.0)
    }

    fn reference(
        &mut self,
        e: &'h Expr,
        target: Ty,
        head: Option<Register>,
    ) -> Result<(Register, Option<Register>)> {
        let mut receiver = None;
        let start = self.body.requests.len();
        if let Some(member) = perry_input::GlobalMember::from_hir(e) {
            self.global(member)?;
        }
        if let Some(call) = perry_input::PrototypeCall::from_hir(e) {
            return Ok((self.prototype_call(call)?, None));
        }
        let rhs = match e {
            Expr::LocalSet(id, value) => {
                let v = match &**value {
                    e if let Some(active) = self.records.declare(*id, e) => {
                        self.literal(&Expr::Bool(active))?
                    }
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
                let width = self.local(*id).width;
                Some(narrow(&mut self.body, width, v))
            }
            _ => None,
        };
        let reg = if let Some(reg) = self.access(e, rhs, head) {
            reg
        } else if let Some((reference, key_source)) =
            perry_input::Reference::bind(e, |child| self.expr(child))?
        {
            use perry_input::{Access, Invocation, MemberKey};
            if matches!(reference.access, Access::Read) {
                receiver = Some(reference.object);
            }
            match (&reference.key, &reference.access) {
                (MemberKey::Named(name, _), Access::Read)
                    if perry_input::collection_getter(name)
                        || self.index.classes.has_method(Invocation::Get, name) =>
                {
                    let target = self.method(Invocation::Get, None, name, 1)?;
                    self.body
                        .call(target, vec![reference.object], None, self.handler)
                }
                (MemberKey::Named(name, _), Access::Assign(value))
                    if self.index.classes.has_method(Invocation::Set, name) =>
                {
                    let target = self.method(Invocation::Set, None, name, 2)?;
                    self.body
                        .call(target, vec![reference.object, *value], None, self.handler);
                    *value
                }
                (
                    key,
                    Access::Read
                    | Access::Assign(_)
                    | Access::ReflectSet(..)
                    | Access::ReflectGet(..)
                    | Access::Update { .. },
                ) if self.index.accessors.observes(key, key_source) => {
                    let index = match *key {
                        MemberKey::Named(n, _) => self.literal(&Expr::String(n.into()))?,
                        MemberKey::Computed(r, _) => r,
                    };
                    self.accessor(reference.object, index, reference.access)?
                }
                _ => self.body.project(reference, self.types),
            }
        } else {
            self.operand(e, target)?
        };
        if target != Ty::OPEN
            && reg as usize >= start
            && self.body.requests[reg as usize] == Ty::OPEN
        {
            self.body.requests[reg as usize] = target;
        }
        Ok((reg, receiver))
    }

    fn arguments(
        &mut self,
        prefix: &mut Vec<Register>,
        args: impl Iterator<Item = (&'h Expr, bool)>,
    ) -> Result<Option<Register>> {
        let mut tail = None;
        for (expr, spread) in args {
            let item = self.expr(expr)?;
            let item = if spread { self.spread(item)? } else { item };
            let list = if spread && tail.is_none() {
                self.types.list_literal()
            } else {
                Ty::OPEN
            };
            self.body.argument(prefix, &mut tail, item, spread, list);
        }
        Ok(tail)
    }

    fn append(
        &mut self,
        list: Register,
        args: impl ExactSizeIterator<Item = (&'h Expr, bool)>,
    ) -> Result<Register> {
        use perry_mir::site::Sequence;
        let mut prefix = Vec::with_capacity(args.len());
        let tail = self.arguments(&mut prefix, args)?;
        for value in prefix {
            self.body
                .sequence(list, Property::Element, Sequence::Append, value);
        }
        if let Some(tail) = tail {
            self.body.collect(list, tail, perry_mir::site::Extent::Live);
        }
        Ok(self.length(list))
    }

    fn length(&mut self, list: Register) -> Register {
        let length = self.types.intern_name("length");
        let out = self.body.register();
        self.body
            .member(list, Key::Fixed(Property::Field(length)), Port::Read(out));
        out
    }

    fn method(
        &mut self,
        invocation: perry_input::Invocation,
        method: Option<perry_input::Method<'_>>,
        name: &str,
        arity: usize,
    ) -> Result<Callee> {
        let key = self.types.intern_name(name);
        let instance = (key, invocation, arity);
        if let Some(t) = self.index.methods.get(&instance) {
            return Ok(t.clone());
        }
        let count =
            u32::try_from(arity).map_err(|_| Diagnostic::internal("too many method arguments"))?;
        let signature = || Summary {
            arity: count,
            requests: vec![Ty::OPEN; arity],
            ..Default::default()
        };
        let mut own = signature();
        let result = if invocation == perry_input::Invocation::Set {
            own.member(0, Key::Fixed(Property::Field(key)), Port::Write(1));
            1
        } else {
            let f = if invocation == perry_input::Invocation::Call
                && self.index.accessors.may_override(name)
            {
                // The property test ran before the arguments, so the missing branch cannot reread it.
                own.scalar(Ty::VOID)
            } else {
                let f = own.register();
                own.member(0, Key::Fixed(Property::Field(key)), Port::Read(f));
                f
            };
            if invocation == perry_input::Invocation::Call {
                let args = std::iter::once(f).chain(1..count).collect();
                own.callback(Some(0), args, None, None)
            } else {
                f
            }
        };
        let property = self.index.prepared_method(own, result);
        let mut builtins = self.class_methods(invocation, name, count)?;
        if invocation == perry_input::Invocation::Call && matches!(name, "call" | "apply" | "bind")
        {
            let mut method = Input::new(self.ctx, self.types, self.index);
            method.body = signature();
            let result = method.function_method(name, count);
            let body = method.finish();
            let id = self.index.prepared_method(body, result);
            builtins.push((super::body::Receiver::Function, id));
        }
        use perry_mir::iteration::CollectionKind::{Map, Set};
        for kind in [Map, Set] {
            if let Some(script) = invocation.collection_script(kind, name) {
                let ty = self.types.collection(self.ctx, kind)?;
                builtins.push((
                    super::body::Receiver::Branded(ty, self.types.literal(kind.name())),
                    self.index.builtin(script)?,
                ));
            }
        }
        if matches!(
            method,
            Some(perry_input::Method::Visit(perry_input::ArrayVisit::Map, ..))
        ) {
            for (&ty, &(_, script)) in self
                .types
                .ty_slice(self.types.views)
                .iter()
                .zip(perry_input::VIEWS)
            {
                builtins.push((
                    super::body::Receiver::Native(ty),
                    self.index.builtin(script)?,
                ));
            }
        } else if invocation == perry_input::Invocation::Call
            && let Some(script) = perry_input::view_method(name)
        {
            let view = self.index.builtin(script)?;
            builtins.extend(
                self.types
                    .ty_slice(self.types.views)
                    .iter()
                    .map(|&ty| (super::body::Receiver::Native(ty), view)),
            );
        }
        if let Some(perry_input::Method::Array(script, ..)) = method {
            builtins.push((super::body::Receiver::Array, self.index.builtin(script)?));
        } else if let Some(method) = method
            && !matches!(method, perry_input::Method::Collection(..))
        {
            let mut visitor = Input::new(self.ctx, self.types, self.index);
            visitor.body = signature();
            use super::body::Receiver;
            let (receiver, value) = match method {
                perry_input::Method::Visit(op, ..) => {
                    let f = if count > 1 {
                        1
                    } else {
                        visitor.body.scalar(Ty::VOID)
                    };
                    (
                        Receiver::Array,
                        visitor.visit(op, 0, f, (count > 2).then_some(2))?,
                    )
                }
                perry_input::Method::Headers(op, ..) => {
                    let ty = visitor.types.headers(visitor.ctx);
                    let value = visitor.body.compute(Expression::Run(
                        op,
                        0,
                        (count > 1).then_some(1),
                        (count > 2).then_some(2),
                    ));
                    (Receiver::Native(ty), value)
                }
                perry_input::Method::Push(_) => {
                    for value in 1..count {
                        visitor.body.sequence(
                            0,
                            Property::Element,
                            perry_mir::site::Sequence::Append,
                            value,
                        );
                    }
                    (Receiver::Array, visitor.length(0))
                }
                perry_input::Method::Text(op, _) => {
                    let result = visitor.body.compute(Expression::Run(
                        op,
                        0,
                        (count > 1).then_some(1),
                        (count > 2).then_some(2),
                    ));
                    if let Some(array) = perry_input::array_method(name) {
                        builtins.push((Receiver::Array, visitor.index.builtin(array)?));
                    }
                    (Receiver::Text, result)
                }
                _ => return Err(Diagnostic::internal("method has no receiver selector")),
            };
            let visit = visitor.finish();
            let builtin = self.index.prepared_method(visit, value);
            if matches!(
                method,
                perry_input::Method::Visit(
                    perry_input::ArrayVisit::Find
                        | perry_input::ArrayVisit::FindIndex
                        | perry_input::ArrayVisit::Reduce
                        | perry_input::ArrayVisit::Some,
                    ..
                )
            ) {
                builtins.push((Receiver::Typed, builtin));
            }
            builtins.push((receiver, builtin));
        }
        if let Some(router) =
            super::dispatch::guarded_member(self.types, count, &builtins, property)
        {
            let dispatch = self.index.prepare("<receiver>", router);
            builtins.push((super::body::Receiver::Dynamic, dispatch));
        }
        let target = Callee::Member {
            builtins: std::rc::Rc::new(builtins),
            property,
        };
        self.index.methods.insert(instance, target.clone());
        Ok(target)
    }

    fn error(
        &mut self,
        kind: &str,
        message: Option<Register>,
        options: Option<Register>,
    ) -> Result<Expression> {
        let class = self.literal(&Expr::String(kind.into()))?;
        Ok(Expression::Run(
            perry_input::Routine::NewError,
            class,
            message,
            options,
        ))
    }

    fn visit(
        &mut self,
        method: perry_input::ArrayVisit,
        list: Register,
        callback: Register,
        seed: Option<Register>,
    ) -> Result<Register> {
        use super::member::{Edit, Member};
        use perry_input::ArrayVisit as V;
        use perry_mir::site::{Extent, Sequence};
        let mut started = None;
        let initial = match method {
            V::Map | V::Filter => self.body.fresh(self.types.list_literal()),
            V::ForEach | V::Find => self.body.scalar(Ty::VOID),
            V::Some | V::Every => self.literal(&Expr::Bool(matches!(method, V::Every)))?,
            V::FindIndex => self.literal(&Expr::Number(-1.))?,
            V::Reduce => match seed {
                Some(seed) => seed,
                None => {
                    let flag = self.body.register();
                    let no = self.literal(&Expr::Bool(false))?;
                    self.body.effects.push(Effect::Copy(no, Place::Local(flag)));
                    started = Some(flag);
                    self.body.register()
                }
            },
        };
        let result = if started.is_some() || matches!(method, V::Map | V::Filter | V::ForEach) {
            initial
        } else {
            let r = self.body.register();
            self.body
                .effects
                .push(Effect::Copy(initial, Place::Local(r)));
            r
        };
        let function = self.body.require_callback(callback);
        let item = self.body.iterate(list, Extent::Snapshot);
        let index = self.body.compute(Expression::Position);
        let present = !matches!(method, V::Find | V::FindIndex);
        if present {
            let r = self.body.register();
            self.body.effects.push(Effect::Access(Member {
                base: list,
                receiver: list,
                key: Key::Computed(index),
                edit: Edit::Has(r),
            }));
            self.body.boundary(Branch::If(r));
        }
        if let Some(flag) = started {
            self.body.boundary(Branch::If(flag));
        }
        let args = if matches!(method, V::Reduce) {
            vec![function, result, item, index, list]
        } else {
            vec![function, item, index, list]
        };
        let receiver = if matches!(method, V::Reduce) {
            None
        } else {
            seed
        };
        let value = self
            .body
            .invoke_callback(receiver, args, None, self.handler, Some(callback));
        match method {
            V::Map => self
                .body
                .sequence(result, Property::Element, Sequence::Append, value),
            V::Filter => {
                self.body.boundary(Branch::If(value));
                self.body
                    .sequence(result, Property::Element, Sequence::Append, item);
                self.body.boundary(Branch::End);
            }
            V::ForEach => {}
            V::Reduce => {
                self.body
                    .effects
                    .push(Effect::Copy(value, Place::Local(result)));
                if let Some(flag) = started {
                    self.body.boundary(Branch::Else);
                    self.body
                        .effects
                        .push(Effect::Copy(item, Place::Local(result)));
                    let yes = self.literal(&Expr::Bool(true))?;
                    self.body
                        .effects
                        .push(Effect::Copy(yes, Place::Local(flag)));
                    self.body.boundary(Branch::End);
                }
            }
            V::Some | V::Every | V::Find | V::FindIndex => {
                let test = if matches!(method, V::Every) {
                    self.body
                        .compute(Expression::Unary(perry_hir::ir::UnaryOp::Not, value))
                } else {
                    value
                };
                self.body.boundary(Branch::If(test));
                let found = match method {
                    V::Find => item,
                    V::FindIndex => index,
                    _ => self.literal(&Expr::Bool(matches!(method, V::Some)))?,
                };
                self.body
                    .effects
                    .push(Effect::Copy(found, Place::Local(result)));
                self.body.boundary(Branch::Break(None));
                self.body.boundary(Branch::End);
            }
        }
        if matches!(method, V::Map) {
            self.body.boundary(Branch::Else);
            self.body
                .element(result, Property::Element, &ArrayElement::Hole, None);
        }
        if present {
            self.body.boundary(Branch::End);
        }
        self.body.boundary(Branch::End);
        if let Some(flag) = started {
            let empty = self
                .body
                .compute(Expression::Unary(perry_hir::ir::UnaryOp::Not, flag));
            self.body.boundary(Branch::If(empty));
            let message = self.literal(&Expr::String(
                "Reduce of empty array with no initial value".into(),
            ))?;
            let error = self.error("TypeError", Some(message), None)?;
            let exception = self.body.compute(error);
            self.body
                .effects
                .push(Effect::Copy(exception, Place::Exception(self.handler)));
            self.body.boundary(Branch::End);
        }
        Ok(result)
    }

    fn call(
        &mut self,
        callee: &'h Expr,
        args: impl ExactSizeIterator<Item = (&'h Expr, bool)>,
    ) -> Result<Register> {
        use Expression::{Binary, Inspect, Print, Run};
        use perry_hir::ir::BinaryOp::Add;
        use perry_input::Method;
        if let Expr::PropertyGet {
            object, property, ..
        } = callee
            && let Expr::ClassRef(name) = &**object
            && let Some(method) = self.index.classes.static_method(name, property)
        {
            return self.static_call(method, args);
        }
        if let Expr::IndexGet { object, index, .. } = callee
            && matches!(&**index, Expr::WellKnownSymbol("iterator"))
            && args.len() == 0
        {
            let source = self.expr(object)?;
            return self.open(source);
        }
        let method = perry_input::method(callee);
        if let Expr::PropertyGet {
            object: source,
            property: name,
            ..
        } = callee
            && (matches!(
                method,
                Some(
                    Method::Collection(..)
                        | Method::Array(..)
                        | Method::Visit(..)
                        | Method::Headers(..)
                        | Method::Text(
                            perry_input::Routine::Slice
                                | perry_input::Routine::Includes
                                | perry_input::Routine::IndexOf,
                            _
                        )
                )
            ) || (method.is_none()
                && (perry_input::view_method(name).is_some()
                    || perry_input::GeneratorRequest::from_name(name).is_some()
                    || matches!(name.as_str(), "call" | "apply" | "bind")))
                || self
                    .index
                    .classes
                    .has_method(perry_input::Invocation::Call, name)
                    && !matches!(method, Some(Method::Print(_))))
        {
            let receiver = self.expr(source)?;
            let own = self.prepare_method(receiver, name)?;
            let mut operands = Vec::with_capacity(args.len() + 1);
            operands.push(receiver);
            let tail = self.arguments(&mut operands, args)?;
            let target =
                self.method(perry_input::Invocation::Call, method, name, operands.len())?;
            if let Some((present, function)) = own {
                let out = self.body.register();
                self.body.boundary(Branch::If(present));
                let args = std::iter::once(function)
                    .chain(operands[1..].iter().copied())
                    .collect();
                let value = self.body.callback(Some(receiver), args, tail, self.handler);
                self.body
                    .effects
                    .push(Effect::Copy(value, Place::Local(out)));
                self.body.boundary(Branch::Else);
                let value = self.body.call(target, operands, tail, self.handler);
                self.body
                    .effects
                    .push(Effect::Copy(value, Place::Local(out)));
                self.body.boundary(Branch::End);
                return Ok(out);
            }
            return Ok(self.body.call(target, operands, tail, self.handler));
        }
        match method {
            Some(Method::Text(f, obj)) => {
                let r = self.expr(obj)?;
                let mut params = [None; 2];
                for (i, (arg, spread)) in args.enumerate() {
                    if spread {
                        unimplemented!("variadic text operation")
                    }
                    let v = self.expr(arg)?;
                    if let Some(slot) = params.get_mut(i) {
                        *slot = Some(v);
                    }
                }
                return Ok(self.body.compute(Run(f, r, params[0], params[1])));
            }
            Some(Method::Print(stream)) => {
                let mut values = Vec::with_capacity(args.len());
                for (e, spread) in args {
                    if spread {
                        unimplemented!("variadic console output")
                    }
                    values.push(self.expr(e)?);
                }
                let message = match values.split_first() {
                    None => self.body.scalar(self.types.literal("")),
                    Some((&x, [])) => self.body.compute(Inspect(x)),
                    Some((&x, tail)) => {
                        let mut text = self.body.compute(Inspect(x));
                        let space = self.body.scalar(self.types.literal(" "));
                        for &v in tail {
                            text = self.body.compute(Binary(Add, text, space));
                            let part = self.body.compute(Inspect(v));
                            text = self.body.compute(Binary(Add, text, part));
                        }
                        text
                    }
                };
                return Ok(self.body.compute(Print(stream, message)));
            }
            Some(Method::Push(e)) => {
                let list = self.expr(e)?;
                return self.append(list, args);
            }
            _ => {}
        }
        let name = match callee {
            Expr::FuncRef(f) => self.index.functions.get(f).map(|(f, _)| f.name.as_str()),
            Expr::ExternFuncRef { name, .. } => Some(name.as_str()),
            _ => None,
        };
        use perry_input::Helper;
        if let Some(h) =
            perry_input::external_helper(callee).or_else(|| name.and_then(perry_input::helper))
            && (self.scope.has_receiver() || !matches!(h, Helper::ObjectReceiver))
        {
            let mut operands = [None; 4];
            let mut view = None;
            let invalid = || Diagnostic::internal("invalid built-in operands");
            for (i, (x, spread)) in args.enumerate() {
                if spread {
                    return Err(invalid());
                }
                if matches!(h, Helper::Iterator)
                    && i == 1
                    && let Expr::String(name) = x
                {
                    view = perry_mir::iteration::IteratorView::from_name(name.as_str());
                    continue;
                }
                *operands.get_mut(i).ok_or_else(invalid)? = Some(self.expr(x)?);
            }
            let [Some(a), b, c, _] = operands else {
                return Err(invalid());
            };
            return Ok(match h {
                Helper::Global(script, required) => {
                    let target = self.index.script(script)?;
                    let mut inputs = operands.into_iter().flatten().collect::<Vec<_>>();
                    if let Some(required) = required {
                        inputs.push(self.literal(&Expr::Bool(required))?);
                    }
                    self.body
                        .call(Callee::Direct(target), inputs, None, self.handler)
                }
                Helper::Append => {
                    self.body.sequence(
                        a,
                        Property::Element,
                        perry_mir::site::Sequence::Append,
                        b.ok_or_else(invalid)?,
                    );
                    self.body.scalar(Ty::VOID)
                }
                Helper::InferName => {
                    use super::arithmetic::{Operands, Yield};
                    let none = self.literal(&Expr::Integer(0))?;
                    self.body.compute(Expression::Service(
                        perry_mir::Intrinsic::JsonSetFunctionName,
                        Operands::Three([b.ok_or_else(invalid)?, a, none]),
                        Yield::Fixed(Ty::VOID),
                    ))
                }
                Helper::OpenIterator => self.open(a)?,
                Helper::Delegate(request) => {
                    self.delegate(request, a, b.ok_or_else(invalid)?, c)?
                }
                Helper::CloseIterator => self.close(a, b.ok_or_else(invalid)?)?,
                Helper::Iterator => self.cursor(a, view.ok_or_else(invalid)?.descriptor())?,
                Helper::Snapshot => {
                    let result = self.body.fresh(self.types.list_literal());
                    for source in operands.into_iter().flatten() {
                        self.body
                            .collect(result, source, perry_mir::site::Extent::Snapshot);
                    }
                    result
                }
                Helper::ObjectReceiver => a,
                Helper::Number => self
                    .body
                    .compute(Expression::Unary(perry_hir::ir::UnaryOp::Pos, a)),
                Helper::Operation(op) => self.body.compute(Run(op, a, b, c)),
                Helper::Native(intrinsic) => {
                    use perry_mir::Intrinsic;
                    if matches!(intrinsic, Intrinsic::JsonArrayPush) {
                        self.body.effects.push(Effect::Copy(a, Place::Outside));
                    }
                    if matches!(intrinsic, Intrinsic::NewCollectionEntry) {
                        self.body
                            .effects
                            .push(Effect::Copy(b.ok_or_else(invalid)?, Place::Outside));
                    }
                    if matches!(
                        intrinsic,
                        Intrinsic::NewCollectionEntry | Intrinsic::SetCollectionSlot
                    ) {
                        self.body
                            .effects
                            .push(Effect::Copy(c.ok_or_else(invalid)?, Place::Outside));
                    }
                    let args = super::arithmetic::Operands::bind(operands, intrinsic.arity())
                        .ok_or_else(invalid)?;
                    self.service(intrinsic, args)?
                }
                Helper::Layouts => {
                    self.body
                        .compute(Run(perry_input::Routine::MatchingArrays, a, b, c))
                }
            });
        }
        let mut arguments = Vec::with_capacity(args.len() + 1);
        let mut receiver = None;
        let target = match callee {
            Expr::ExternFuncRef { name, .. } if self.index.imports.contains_key(name.as_str()) => {
                self.index.import(name, self.ctx, self.types)?
            }
            Expr::FuncRef(id) => {
                let template = self
                    .index
                    .template_of_func(*id)
                    .ok_or_else(|| Diagnostic::internal("missing call template"))?;
                if matches!(self.index.view(template).scope, Scope::Callback(_)) {
                    arguments.push(self.body.scalar(Ty::VOID));
                }
                Some(template)
            }
            _ => {
                let (value, base) = self.reference(callee, Ty::OPEN, None)?;
                receiver = base;
                arguments.push(value);
                None
            }
        };
        let spread = self.arguments(&mut arguments, args)?;
        Ok(match target {
            Some(target) => self
                .body
                .call(Callee::Direct(target), arguments, spread, self.handler),
            None if perry_input::may_be_builtin(callee) => {
                arguments[0] = self.body.require_callback(arguments[0]);
                self.body
                    .invoke_callback(receiver, arguments, spread, self.handler, None)
            }
            None => self
                .body
                .callback(receiver, arguments, spread, self.handler),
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
                            Expr::String(s) => self.types.literal(s.as_str()),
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

    fn object_parts(&mut self, parts: &'h [perry_hir::ir::ObjectPart]) -> Result<Register> {
        use perry_hir::ir::ObjectPart;
        use perry_input::Routine;
        let object = self.body.compute(Expression::Registry);
        for part in parts {
            let (op, key, value) = match part {
                ObjectPart::Spread(src) => (Routine::CopyProperties, self.expr(src)?, None),
                ObjectPart::Define(name, value) => {
                    let key = self.body.scalar(self.types.literal(name));
                    (Routine::Define, key, Some(self.expr(value)?))
                }
                ObjectPart::Computed { key, value } => {
                    let raw = self.expr(key)?;
                    let key = if matches!(&**key, Expr::WellKnownSymbol(_)) {
                        raw
                    } else {
                        self.body
                            .compute(Expression::Run(Routine::PropertyKey, raw, None, None))
                    };
                    (Routine::Define, key, Some(self.expr(value)?))
                }
            };
            self.body
                .effects
                .push(Effect::Copy(value.unwrap_or(key), Place::Outside));
            self.body
                .compute(Expression::Run(op, object, Some(key), value));
        }
        Ok(object)
    }

    fn enumerate(&mut self, src: Register, output: Enumeration) -> Register {
        use perry_input::Routine;
        use perry_mir::site::{Extent, Sequence};
        let result = match output {
            Enumeration::Headers => self.body.fresh(self.types.headers(self.ctx)),
            _ => self.body.fresh(self.types.list_literal()),
        };
        let keys = self
            .body
            .compute(Expression::Run(Routine::ObjectKeys, src, None, None));
        let key = self.body.iterate(keys, Extent::Snapshot);
        let value = self.body.register();
        self.body.member(src, Key::Computed(key), Port::Read(value));
        match output {
            Enumeration::Headers => {
                self.body.compute(Expression::Run(
                    Routine::HeaderAppend,
                    result,
                    Some(key),
                    Some(value),
                ));
            }
            Enumeration::Entries | Enumeration::Values => {
                let item = if matches!(output, Enumeration::Entries) {
                    let pair = self.body.fresh(self.types.list_literal());
                    self.body
                        .sequence(pair, Property::item(0), Sequence::Append, key);
                    self.body
                        .sequence(pair, Property::item(1), Sequence::Append, value);
                    pair
                } else {
                    value
                };
                self.body
                    .sequence(result, Property::Element, Sequence::Append, item);
            }
        }
        self.body.boundary(Branch::End);
        result
    }

    fn module_value(&mut self, binding: ModuleBinding) -> Result<Register> {
        let local = self.body.register();
        self.body.links.push(Link {
            address: self.index.module_slot(binding)?,
            local,
            read: true,
            write: false,
        });
        Ok(local)
    }

    fn iterate(&mut self, op: perry_input::IteratorAction<'h>, target: Ty) -> Result<Register> {
        use perry_input::IteratorAction as A;
        use perry_input::Routine::{RequireObject, StartIterator};
        use perry_mir::site::{Extent, Sequence};
        match op {
            A::RequireObject(x) => {
                let v = self.expr(x)?;
                self.body
                    .compute(Expression::Run(RequireObject, v, None, None));
                Ok(v)
            }
            A::Select(value) => self.expecting(value, target, None),
            A::Open(x) => {
                let source = self.expr(x)?;
                if self.iterates_protocol() {
                    self.open(source)
                } else {
                    Ok(source)
                }
            }
            A::Finish(cursor, done, reason) => {
                let cursor = self.expr(cursor)?;
                let done = self.expr(done)?;
                let completion = self.optional(reason)?;
                if self.iterates_protocol() {
                    self.close_if_active(cursor, done, reason.is_some())?;
                }
                Ok(completion)
            }
            A::Start(x) => {
                let source = self.expr(x)?;
                if self.iterates_protocol() {
                    return Ok(self.field(source, "next"));
                }
                Ok(self
                    .body
                    .compute(Expression::Run(StartIterator, source, None, None)))
            }
            A::Pull {
                source,
                cursor,
                write,
            } => {
                let source = self.expr(source)?;
                let from = self
                    .access(&Expr::LocalGet(cursor), None, None)
                    .expect("iterator cursor");
                if self.iterates_protocol() {
                    let (step, done) = self.next(source, from)?;
                    if let Some(to) = write {
                        let more = self
                            .body
                            .compute(Expression::Unary(perry_hir::ir::UnaryOp::Not, done));
                        self.body.boundary(Branch::If(more));
                        let item = self.field(step, "value");
                        self.access(to, Some(item), None);
                        self.body.boundary(Branch::End);
                    }
                    return Ok(done);
                }
                let done = self.body.register();
                let yes = self.literal(&Expr::Bool(true))?;
                let no = self.literal(&Expr::Bool(false))?;
                let one = self.literal(&Expr::Integer(1))?;
                self.body
                    .effects
                    .push(Effect::Copy(yes, Place::Local(done)));
                let item = self.body.iterate(source, Extent::Resume(from));
                let position = self.body.compute(Expression::Position);
                let next = self.body.compute(Expression::Binary(
                    perry_hir::ir::BinaryOp::Add,
                    position,
                    one,
                ));
                let local = Local::resolve(&mut self.locals, &mut self.body, cursor);
                local.binding.record(Event::Assign);
                local.store(&mut self.body, next);
                if let Some(to) = write {
                    self.access(to, Some(item), None);
                }
                self.body.effects.push(Effect::Copy(no, Place::Local(done)));
                self.body.boundary(Branch::Break(None));
                self.body.boundary(Branch::End);
                Ok(done)
            }
            A::Append(list, item) => {
                let list = self.expr(list)?;
                let item = self.expr(item)?;
                self.body
                    .sequence(list, Property::Element, Sequence::Append, item);
                Ok(list)
            }
            A::Close => self.optional(None),
        }
    }

    fn list(&mut self, items: &'h [Expr]) -> Result<Register> {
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
        Ok(list)
    }

    fn operand(&mut self, e: &'h Expr, target: Ty) -> Result<Register> {
        use perry_input::Routine::*;
        if matches!(e, Expr::GlobalGet(0) | Expr::GlobalThisExpr) {
            self.index.realm = true;
            if self.index.errors.is_empty() {
                for name in Classes::ERRORS {
                    let mut body = Summary {
                        arity: 2,
                        requests: vec![Ty::OPEN; 2],
                        ..Default::default()
                    };
                    let kind = body.scalar(self.types.literal(name));
                    let value = body.compute(Expression::Run(
                        perry_input::Routine::NewError,
                        kind,
                        Some(0),
                        Some(1),
                    ));
                    body.effects.push(Effect::Copy(value, Place::Result));
                    let id = self.index.prepare(name, body);
                    self.types
                        .func(crate::engine::types::FuncIdentity::Static(id));
                    self.index.errors.push(id);
                }
            }
            return self.module_value(ModuleBinding::Global);
        }
        if let Some(op) = self.records.action(e) {
            return self.iterate(op, target);
        }
        if let Some(re) = perry_input::regexp(e) {
            return self.regexp(re);
        }
        if let Some((script, args, mapper)) = perry_input::binary_data(e) {
            let target = self.index.script(script)?;
            let mut arguments = args
                .iter()
                .map(|x| self.expr(x))
                .collect::<Result<Vec<_>>>()?;
            if let Some(callback) = mapper {
                let template = self.index.script(callback)?;
                self.types
                    .func(crate::engine::types::FuncIdentity::Static(template));
                let identity = self.module_value(ModuleBinding::Function(template))?;
                if arguments.is_empty() {
                    arguments.push(self.body.scalar(Ty::VOID));
                }
                if arguments.len() > 1 {
                    arguments[1] = identity
                } else {
                    arguments.push(identity)
                }
            }
            return Ok(self
                .body
                .call(Callee::Direct(target), arguments, None, self.handler));
        }
        if let Some(c) = perry_input::collection(e)
            && c.name == c.kind.name()
        {
            let ty = self.types.collection(self.ctx, c.kind)?;
            let mut values = c.args.iter().map(|item| self.expr(item));
            let first = values.next().transpose()?;
            for other in values {
                other?;
            }
            let r = self.body.fresh(ty);
            if let Some(items) = first {
                let target = self.index.builtin(c.initializer())?;
                self.body
                    .call(Callee::Direct(target), vec![r, items], None, self.handler);
            }
            return Ok(r);
        }
        if let Some((method, receiver, callback, initial)) = perry_input::ArrayVisit::from_hir(e) {
            let list = self.expr(receiver)?;
            let callable = self.expr(callback)?;
            let seed = initial.map(|e| self.expr(e)).transpose()?;
            return self.visit(method, list, callable, seed);
        }
        if let Some(op) = perry_input::PromiseOperation::from_hir(e) {
            use perry_input::PromiseOperation;
            let (mode, value) = match op {
                PromiseOperation::Timer(duration, value) => {
                    let delay = match duration {
                        Some(d) => self.expr(d)?,
                        None => self.body.scalar(self.types.number_literal(1.)),
                    };
                    (Suspension::Timer(delay), value)
                }
                PromiseOperation::Reject(value) => (Suspension::Reject, value),
                PromiseOperation::Resolve(value) => (Suspension::Resolve, value),
            };
            let v = self.optional(value)?;
            return Ok(self.body.resume(v, mode));
        }
        let run = |op, x| Expression::Run(op, x, None, None);
        let op = match e {
            Expr::GetIterator(value) => {
                let source = self.expr(value)?;
                return self.open(source);
            }
            Expr::LinkGeneratorPrototype {
                obj,
                fixed_state: true,
                is_async: false,
                i32_controls,
                i1_controls,
            } => return self.generator(obj, i32_controls, i1_controls),
            Expr::ScopedTemp { id, value, body } => {
                let v = self.expr(value)?;
                let saved = self.locals.remove(id);
                let local = Local::resolve(&mut self.locals, &mut self.body, *id);
                local.binding.record(Event::Declare {
                    value: true,
                    repeated: false,
                });
                local.store(&mut self.body, v);
                let result = self.expecting(body, target, None)?;
                if let Some(local) = self.locals.remove(id) {
                    local.finish(&mut self.body, self.index.source.declarations(), *id);
                }
                if let Some(previous) = saved {
                    self.locals.insert(*id, previous);
                }
                return Ok(result);
            }
            Expr::This => return self.scope.receiver(),
            Expr::Await(inner, _) => {
                let result = self.expr(inner)?;
                return Ok(self.body.resume(result, Suspension::Await(self.handler)));
            }
            Expr::FuncRef(id) => {
                let template = self
                    .index
                    .template_of_func(*id)
                    .ok_or_else(|| Diagnostic::internal("missing function reference"))?;
                self.types
                    .func(crate::engine::types::FuncIdentity::Static(template));
                return self.module_value(ModuleBinding::Function(template));
            }
            Expr::Closure {
                params,
                body,
                captures,
                captures_this: false,
                captures_new_target: false,
                is_async,
                is_arrow,
                ..
            } => {
                let scope = if *is_arrow {
                    Scope::Function
                } else {
                    Scope::function(body, !captures.is_empty())
                };
                return self.closure(
                    Definition {
                        scope,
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
                if let [source] = args.as_slice()
                    && matches!(
                        perry_input::GlobalMember::from_hir(callee),
                        Some(perry_input::GlobalMember {
                            owner: Some("Array"),
                            key: "from",
                            ..
                        })
                    )
                {
                    let source = self.expr(source)?;
                    let source = self.spread(source)?;
                    let result = self.body.fresh(self.types.list_literal());
                    self.body
                        .collect(result, source, perry_mir::site::Extent::Snapshot);
                    return Ok(result);
                }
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
            Expr::ObjectSpread { parts } => return self.object_parts(parts),
            Expr::ObjectValues(src) | Expr::ObjectEntries(src) => {
                let src = self.expr(src)?;
                let output = if matches!(e, Expr::ObjectEntries(_)) {
                    Enumeration::Entries
                } else {
                    Enumeration::Values
                };
                return Ok(self.enumerate(src, output));
            }
            Expr::ObjectFromEntries(src) => {
                use perry_mir::site::Extent;
                let source = self.expr(src)?;
                let result = self.body.compute(Expression::Registry);
                let pair = self.body.iterate(source, Extent::Snapshot);
                let key = self.body.register();
                self.body
                    .member(pair, Key::Fixed(Property::item(0)), Port::Read(key));
                let value = self.body.register();
                self.body
                    .member(pair, Key::Fixed(Property::item(1)), Port::Read(value));
                let name = self.body.compute(run(PropertyKey, key));
                self.body
                    .compute(Expression::Run(Define, result, Some(name), Some(value)));
                self.body.boundary(Branch::End);
                return Ok(result);
            }
            Expr::Object(entries) => {
                return self.object(target, entries.iter().map(|(n, e)| (n.as_str(), e)));
            }
            Expr::ClassRef(_)
            | Expr::ClassMethodHome { .. }
            | Expr::ObjectSuperMethodCall { .. }
            | Expr::SuperMethodCall { .. }
            | Expr::SuperCall(..)
            | Expr::RegisterClassParentDynamic { .. }
            | Expr::StaticFieldGet { .. }
            | Expr::StaticFieldSet { .. }
            | Expr::StaticMethodCall { .. }
            | Expr::NewDynamic { .. } => return self.class_operand(e),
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
                if class_name.as_str() == "Array" {
                    if let [arg] = args.as_slice() {
                        let value = self.expr(arg)?;
                        return Ok(self.body.compute(run(ConstructArray, value)));
                    }
                    return self.list(args);
                }
                if class_name.as_str() == "Headers" {
                    let init = args.first().map(|arg| self.expr(arg)).transpose()?;
                    for extra in args.iter().skip(1) {
                        self.expr(extra)?;
                    }
                    return Ok(match init {
                        Some(r) if !matches!(args.first(), Some(Expr::Undefined)) => {
                            self.enumerate(r, Enumeration::Headers)
                        }
                        _ => self.body.fresh(self.types.headers(self.ctx)),
                    });
                }
                return self.construct_class(class_name, args);
            }
            Expr::Array(items, _) => return self.list(items),
            Expr::IteratorToArray(value) => {
                let source = self.expr(value)?;
                let source = self.spread(source)?;
                let list = self.body.fresh(self.types.list_literal());
                self.body
                    .collect(list, source, perry_mir::site::Extent::Live);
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
                            let source = self.expr(e)?;
                            Some(self.spread(source)?)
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
                let object = self
                    .access(&Expr::LocalGet(*array_id), None, None)
                    .expect("array binding");
                let spread = matches!(e, Expr::ArrayPushSpread { .. });
                return self.append(object, std::iter::once((&**value, spread)));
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
                return self.literal(e);
            }
            Expr::Compare {
                op, left, right, ..
            } => Expression::Compare(*op, self.expr(left)?, self.expr(right)?),
            Expr::Binary {
                op, left, right, ..
            } => Expression::Binary(*op, self.expr(left)?, self.expr(right)?),
            Expr::Unary { op, operand } => Expression::Unary(*op, self.expr(operand)?),
            Expr::ErrorNew(message, _) => {
                self.index.realm = true;
                let message = message.as_deref().map(|x| self.expr(x)).transpose()?;
                self.error("Error", message, None)?
            }
            Expr::TypeErrorNew(m, _)
            | Expr::RangeErrorNew(m, _)
            | Expr::ReferenceErrorNew(m, _)
            | Expr::SyntaxErrorNew(m, _) => {
                self.index.realm = true;
                let name = match e {
                    Expr::TypeErrorNew(..) => "TypeError",
                    Expr::RangeErrorNew(..) => "RangeError",
                    Expr::ReferenceErrorNew(..) => "ReferenceError",
                    _ => "SyntaxError",
                };
                let message = self.expr(m)?;
                self.error(name, Some(message), None)?
            }
            Expr::ErrorMessage(x) => {
                let base = self.expr(x)?;
                let dest = self.body.register();
                let key = self.types.intern_name("message");
                self.body
                    .member(base, Key::Fixed(Property::Field(key)), Port::Read(dest));
                return Ok(dest);
            }
            Expr::JsonParse(x) | Expr::JsonParseTyped { text: x, .. } => {
                run(JsonParse, self.expr(x)?)
            }
            Expr::JsonStringify(x) => {
                let v = self.expr(x)?;
                run(JsonStringify, self.observe_json(v)?)
            }
            Expr::JsonStringifyFull(x, replacer, space)
                if matches!(**replacer, Expr::Null | Expr::Undefined)
                    && matches!(**space, Expr::Null | Expr::Undefined) =>
            {
                let v = self.expr(x)?;
                run(JsonStringify, self.observe_json(v)?)
            }
            Expr::ReflectApply {
                func,
                this_arg,
                args,
            } if matches!(&**args, Expr::Array(..)) => {
                let Expr::Array(items, _) = &**args else {
                    unreachable!()
                };
                let op = perry_input::prototype_call(func);
                let callback = if op.is_none() {
                    Some(self.expr(func)?)
                } else {
                    None
                };
                let this = self.expr(this_arg)?;
                let mut operands = Vec::with_capacity(items.len() + 1);
                operands.extend(callback);
                for arg in items {
                    operands.push(self.expr(arg)?);
                }
                match op {
                    Some(op) => run(op, this),
                    None => {
                        return Ok(self.body.callback(Some(this), operands, None, self.handler));
                    }
                }
            }
            Expr::InstanceOf {
                expr, ty, ty_expr, ..
            } if self.index.classes.contains(ty) => {
                let v = self.expr(expr)?;
                let constructor = if let Some(rhs) = ty_expr {
                    self.expr(rhs)?
                } else {
                    self.class_value(self.index.classes.get(ty)?)?
                };
                let prototype = self.prototype(constructor);
                Expression::Run(HasPrototype, v, Some(prototype), None)
            }
            Expr::InstanceOf {
                expr, ty, ty_expr, ..
            } if perry_input::global_constructor(ty, ty_expr.as_deref()) => {
                let v = self.expr(expr)?;
                let name = self.literal(&Expr::String(ty.clone().into()))?;
                Expression::Run(InstanceOf, v, Some(name), None)
            }
            Expr::WellKnownSymbol(name) => return self.well_known(name),
            Expr::SymbolFor(x) => {
                self.index.symbols[1] = true;
                let registry = self.module_value(ModuleBinding::Symbols(true))?;
                let key = self.expr(x)?;
                Expression::Run(InternSymbol, registry, Some(key), None)
            }
            Expr::SymbolNew(x) => run(NewSymbol, self.optional(x.as_deref())?),
            Expr::SymbolKeyFor(x) => run(SymbolKey, self.expr(x)?),
            Expr::SymbolDescription(x) => run(Description, self.expr(x)?),
            Expr::ArrayIsArray(x) => run(ArrayIsArray, self.expr(x)?),
            Expr::Void(x) => {
                self.expr(x)?;
                return self.optional(None);
            }
            Expr::ArrayJoin { array, separator } => Expression::Run(
                Join,
                self.expr(array)?,
                separator.as_deref().map(|s| self.expr(s)).transpose()?,
                None,
            ),
            Expr::ObjectGetOwnPropertyNames(x) => run(OwnNames, self.expr(x)?),
            Expr::ObjectGetOwnPropertySymbols(x) => run(OwnSymbols, self.expr(x)?),
            Expr::ObjectGetOwnPropertyDescriptor(x, k) => {
                Expression::Run(OwnDescriptor, self.expr(x)?, Some(self.expr(k)?), None)
            }
            Expr::ObjectDefineProperty(x, k, d) => {
                let obj = self.expr(x)?;
                let k = self.expr(k)?;
                let define = if accessors::may_define_accessor(d, &self.index.literals) {
                    DefineProperty
                } else {
                    DefineData
                };
                let declared = match &**d {
                    Expr::Object(fields) => fields.iter().any(|(n, _)| n == "value"),
                    Expr::New {
                        class_name, args, ..
                    } => self
                        .index
                        .literals
                        .fields(class_name, args.len())
                        .is_some_and(|fs| fs.iter().any(|f| f.name == "value")),
                    _ => false,
                };
                let d = self.expr(d)?;
                if define == DefineData && declared {
                    let v = self.field(d, "value");
                    self.body
                        .compute(Expression::Property(super::arithmetic::Resolution::Define(
                            obj, k, d, v,
                        )));
                } else {
                    self.body
                        .compute(Expression::Run(define, obj, Some(k), Some(d)));
                }
                return Ok(obj);
            }
            Expr::ObjectDefineProperties(x, d) | Expr::ObjectSetPrototypeOf(x, d) => {
                let obj = self.expr(x)?;
                let d = self.expr(d)?;
                let op = if matches!(e, Expr::ObjectDefineProperties(..)) {
                    DefineProperties
                } else {
                    SetPrototype
                };
                self.body.compute(Expression::Run(op, obj, Some(d), None));
                return Ok(obj);
            }
            Expr::ObjectFreeze(x) | Expr::ObjectSeal(x) | Expr::ObjectPreventExtensions(x) => {
                use perry_mir::integrity;
                let flags = match e {
                    Expr::ObjectFreeze(_) => integrity::FROZEN,
                    Expr::ObjectSeal(_) => integrity::SEALED,
                    _ => integrity::NON_EXTENSIBLE,
                };
                let obj = self.expr(x)?;
                self.body.compute(run(SetIntegrity(flags), obj));
                return Ok(obj);
            }
            Expr::ObjectAssign { target, sources } => {
                let target = self.expr(target)?;
                let inputs = sources
                    .iter()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                self.body.compute(run(RequireObject, target));
                let object = self.body.compute(run(ToObject, target));
                let copy = self.index.script("copyProperties")?;
                for input in inputs {
                    self.body.call(
                        Callee::Direct(copy),
                        vec![object, input],
                        None,
                        self.handler,
                    );
                }
                return Ok(object);
            }
            Expr::ObjectIs(x, y) => {
                Expression::Run(SameValue, self.expr(x)?, Some(self.expr(y)?), None)
            }
            Expr::ObjectIsFrozen(x) => run(IsFrozen, self.expr(x)?),
            Expr::ObjectIsSealed(x) => run(IsSealed, self.expr(x)?),
            Expr::ObjectIsExtensible(x) => run(IsExtensible, self.expr(x)?),
            Expr::StructuredClone { value, options } if matches!(&**options, Expr::Undefined) => {
                let x = self.expr(value)?;
                let clone = self.index.script("cloneData")?;
                return Ok(self
                    .body
                    .call(Callee::Direct(clone), vec![x], None, self.handler));
            }
            Expr::ObjectGetPrototypeOf(x) => run(GetPrototype, self.expr(x)?),
            Expr::ObjectCoerce(x) => run(ToObject, self.expr(x)?),
            Expr::ObjectKeys(x) => run(ObjectKeys, self.expr(x)?),
            Expr::ForInKeys(x) => run(ForInKeys, self.expr(x)?),
            Expr::ObjectCreate(x, y) => Expression::Run(
                ObjectCreate,
                self.expr(x)?,
                y.as_deref().map(|arg| self.expr(arg)).transpose()?,
                None,
            ),
            Expr::NumberCoerce(x) => run(Number, self.expr(x)?),
            Expr::BooleanCoerce(x) => run(Boolean, self.expr(x)?),
            Expr::StringCoerce(x) => run(String, self.expr(x)?),
            Expr::TemplateStringCoerce(x) => run(Template, self.expr(x)?),
            Expr::BigIntCoerce(x) => run(BigInt, self.expr(x)?),
            Expr::TypeOf(x) => run(TypeOf, self.expr(x)?),
            Expr::ParseFloat(x) => run(ParseFloat, self.expr(x)?),
            Expr::StringFromCharCode(x) => run(FromCharCode, self.expr(x)?),
            Expr::StringFromCodePoint(x) => run(FromCodePoint, self.expr(x)?),
            Expr::ParseInt { string, radix } => Expression::Run(
                ParseInt,
                self.expr(string)?,
                radix.as_deref().map(|x| self.expr(x)).transpose()?,
                None,
            ),
            Expr::MathImul(x, y) => Expression::Imul(self.expr(x)?, self.expr(y)?),
            Expr::MathMin(args) | Expr::MathMax(args) => {
                use perry_input::Math::{MathMax, MathMin};
                let min = matches!(e, Expr::MathMin(_));
                if args.is_empty() {
                    let ty = self.types.number_literal(if min {
                        f64::INFINITY
                    } else {
                        f64::NEG_INFINITY
                    });
                    return Ok(self.body.scalar(ty));
                }
                let op = if min { MathMin } else { MathMax };
                let v = args
                    .iter()
                    .map(|a| self.expr(a))
                    .collect::<Result<Vec<_>>>()?;
                let mut r = self
                    .body
                    .compute(Expression::Unary(perry_hir::ir::UnaryOp::Pos, v[0]));
                for &x in &v[1..] {
                    r = self.body.compute(Expression::Math(op, Some(r), Some(x)));
                }
                return Ok(r);
            }
            Expr::DateNow => Expression::DateNow,
            Expr::BigInt(digits) => {
                Expression::Magnitude(crate::TypeName::new(self.ctx, digits.clone()))
            }
            _ => {
                if let Some(result) = self.native(e)? {
                    return Ok(result);
                }
                let Some((op, [x, y])) = perry_input::Math::project(e) else {
                    return self.literal(e);
                };
                Expression::Math(
                    op,
                    x.map(|v| self.expr(v)).transpose()?,
                    y.map(|v| self.expr(v)).transpose()?,
                )
            }
        };
        Ok(self.body.compute(op))
    }

    fn literal(&mut self, e: &Expr) -> Result<Register> {
        let ty = match e {
            Expr::Undefined | Expr::Sequence(_) => Ty::VOID,
            Expr::Null => Ty::NULL,
            Expr::String(name) => self.types.literal(name.as_str()),
            Expr::Integer(n) => {
                let ty = self.types.number_literal(*n as f64);
                if let Ok(index) = u32::try_from(*n)
                    && index != u32::MAX
                {
                    return Ok(self.body.compute(Expression::Constant(Value {
                        ty,
                        origin: Provenance::Key(Property::Item(index)),
                    })));
                }
                ty
            }
            Expr::Number(n) => self.types.number_literal(*n),
            Expr::Bool(b) => self.types.boolean_literal(*b),
            _ => unimplemented!("project HIR operand into a summary"),
        };
        Ok(self.body.scalar(ty))
    }
}

fn narrow(body: &mut Summary, width: Option<Integer>, value: Register) -> Register {
    match width {
        Some(w) => body.compute(Expression::Narrow(w, value)),
        None => value,
    }
}
