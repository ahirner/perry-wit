//! Instantiate the reachable part of an instance's graph at an executing call.
//! Code lookup, including looking up a witness, never imports a store.
use super::*;

#[derive(Clone, Copy)]
struct Actuals<'a> {
    site: Site,
    receiver: Refs,
    function: Refs,
    reject: Option<Refs>,
    args: &'a [Value],
    spread: Option<usize>,
}

struct Application<'a> {
    edge: u32,
    actuals: Actuals<'a>,
    mapped: HashMap<OriginId, Refs>,
}

impl Solver<'_, '_> {
    pub(in crate::engine::solve) fn apply_generated(
        &mut self,
        caller: InstanceId,
        expr: Option<ExprIdx>,
        function: Runtime,
        target: InstanceId,
        args: &[Value],
    ) {
        let site = Site::new(caller, Operation::Generated(expr, function));
        let params = self
            .index
            .view(self.instances[target].template)
            .fixed_params();
        let mut inputs = args.to_vec();
        inputs.resize(
            params.max(inputs.len()),
            Value {
                ty: Ty::DYNAMIC,
                refs: Refs::UNKNOWN,
            },
        );
        self.apply_instance(
            Actuals {
                site,
                receiver: Refs::EMPTY,
                function: Refs::EMPTY,
                args: &inputs,
                spread: None,
                reject: None,
            },
            0,
            target,
        );
    }

    fn subscribed_value(&mut self, reader: InstanceId, loc: LocId) -> Value {
        self.subscriptions.read(reader, Fact::Storage(loc));
        self.facts.values[loc]
    }

    fn import_value(&mut self, app: &mut Application<'_>, loc: LocId) -> Value {
        let value = self.subscribed_value(app.actuals.site.owner, loc);
        Value {
            refs: self.import_refs(app, value.refs),
            ..value
        }
    }

    fn import_refs(&mut self, app: &mut Application<'_>, refs: Refs) -> Refs {
        if let Refs::Known(Members::One(id)) = refs {
            return self.import_origin(app, id);
        }
        let mut result = match refs {
            Refs::Known(Members::Empty) | Refs::Pending => return refs,
            Refs::Open(_) => Refs::UNKNOWN,
            _ => Refs::Pending,
        };
        for i in 0..self.facts.origins.members(&refs).len() {
            let id = self.facts.origins.members(&refs)[i];
            let imported = self.import_origin(app, id);
            result = self.facts.origins.join(result, imported);
        }
        result
    }

    fn import_origin(&mut self, app: &mut Application<'_>, id: OriginId) -> Refs {
        if let Some(&refs) = app.mapped.get(&id) {
            return refs;
        }
        let actuals = app.actuals;
        let reader = actuals.site.owner;
        let refs = match self.facts.origins.objects[id].name {
            Origin::Input(instance, port) => {
                let edge = self.facts.origins.edges[app.edge as usize];
                debug_assert_eq!(instance, edge.target);
                match port {
                    Port::Parameter(i) => {
                        let view = self.index.view(self.instances[instance].template);
                        let rest = view
                            .source_params()
                            .filter(|p| Some(p.id) != view.argc)
                            .nth(i)
                            .is_some_and(|p| p.is_rest);
                        let start = actuals.spread.map_or(i, |s| s.min(i));
                        if rest {
                            let site = Site::new(instance, Operation::Rest).import(app.edge);
                            let base = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                            for &arg in actuals.args.iter().skip(start) {
                                self.facts.store(self.types, base, Selector::Element, arg);
                            }
                            base
                        } else if actuals.spread.is_some_and(|s| i >= s) {
                            actuals
                                .args
                                .iter()
                                .skip(start)
                                .fold(Refs::EMPTY, |r, v| self.facts.origins.join(r, v.refs))
                        } else {
                            actuals.args.get(i).map_or(Refs::EMPTY, |v| v.refs)
                        }
                    }
                    Port::Receiver => {
                        if self
                            .index
                            .view(self.instances[instance].template)
                            .captures_this
                        {
                            self.load(actuals.site, actuals.function, Selector::This)
                        } else {
                            actuals.receiver
                        }
                    }
                    Port::Environment(template) => {
                        if template == TemplateId::INIT
                            || matches!(actuals.function, Refs::Pending | Refs::EMPTY)
                        {
                            self.environment(reader, template)
                        } else {
                            self.load(
                                actuals.site,
                                actuals.function,
                                Selector::Environment(template),
                            )
                        }
                    }
                }
            }
            Origin::Alloc(site) => {
                let dest = Origin::Alloc(site.import(app.edge));
                let base = Refs::one(self.facts.origins.intern(dest));
                app.mapped.insert(id, base);
                self.subscriptions.read(reader, Fact::Origin(id));
                for i in 0..self.facts.origins.objects[id].slots.len() {
                    let (key, loc) = self.facts.origins.objects[id].slots[i];
                    let value = self.import_value(app, loc);
                    self.facts.store(self.types, base, key, value);
                }
                return base;
            }
            Origin::Load(site, key) => {
                // A cyclic image reads the last approximation. A change to that
                // approximation is an ordinary dependency of this caller.
                let key_id = (app.edge, id);
                let image = if let Some(&loc) = self.facts.origins.images.get(&key_id) {
                    loc
                } else {
                    let loc = self.facts.alloc(Ty::BOTTOM);
                    self.facts.origins.images.insert(key_id, loc);
                    loc
                };
                let previous = self.subscribed_value(reader, image);
                app.mapped.insert(id, previous.refs);
                let bases = self.import_value(app, self.facts.origins.bases[&id]);
                let loaded = self.facts.load(
                    &mut self.subscriptions,
                    reader,
                    site.import(app.edge),
                    bases.refs,
                    key,
                );
                self.facts.write_refs(image, loaded);
                self.facts.values[image].refs
            }
        };
        app.mapped.insert(id, refs);
        refs
    }

    fn apply_instance(&mut self, actuals: Actuals<'_>, role: usize, target: InstanceId) -> Refs {
        let site = actuals.site;
        let caller = site.owner;
        let edge = self
            .facts
            .origins
            .edges
            .insert_full(Edge {
                caller,
                operation: site.operation,
                role,
                target,
            })
            .0 as u32;
        let mut app = Application {
            edge,
            actuals,
            mapped: HashMap::new(),
        };
        self.subscriptions.read(caller, Fact::Effects(target));
        let count = self.facts.origins.effects.get(&target).map_or(0, Vec::len);
        for i in 0..count {
            let (origin, key, loc) = self.facts.origins.effects[&target][i];
            let base = self.import_origin(&mut app, origin);
            let value = self.import_value(&mut app, loc);
            self.facts.store(self.types, base, key, value);
            if key == Selector::Element {
                for j in 0..self.facts.origins.members(&base).len() {
                    let id = self.facts.origins.members(&base)[j];
                    if let Some(array) = self.allocation_layout(id)
                        && let Some(slot) = self.types.array_storage_loc(array)
                    {
                        let ty = if self.facts.origins.members(&value.refs).contains(&id) {
                            array
                        } else {
                            value.ty
                        };
                        self.write_cell(slot, ty);
                    }
                }
            }
        }
        let result = self.import_value(&mut app, self.instances[target].return_loc);
        let thrown = self.import_value(&mut app, self.instances[target].throw_loc);
        let view = self.index.view(self.instances[target].template);
        if view.is_async {
            let site = Site::new(target, Operation::Promise).import(edge);
            let promise = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
            let ty = self.awaited_type(caller, result.ty);
            self.facts.store(
                self.types,
                promise,
                Selector::Fulfilled,
                Value { ty, ..result },
            );
            self.facts
                .store(self.types, promise, Selector::Rejected, thrown);
            promise
        } else {
            if let Some(promise) = actuals.reject {
                self.facts
                    .store(self.types, promise, Selector::Rejected, thrown);
            } else {
                self.raised.refs = self.facts.origins.join(self.raised.refs, thrown.refs);
            }
            if let TemplateKind::PromiseResolve(_) | TemplateKind::PromiseReject(_) = view.kind {
                let key = if matches!(view.kind, TemplateKind::PromiseResolve(_)) {
                    Selector::Fulfilled
                } else {
                    Selector::Rejected
                };
                self.facts.store(
                    self.types,
                    actuals.function,
                    key,
                    actuals
                        .args
                        .first()
                        .copied()
                        .unwrap_or(Value::scalar(Ty::VOID)),
                );
            }
            result.refs
        }
    }

    fn apply_target(&mut self, actuals: Actuals<'_>, role: usize, target: CallTarget) -> Refs {
        match target.callee() {
            Some(FunctionTarget::Direct(id) | FunctionTarget::Closure(id)) => {
                self.apply_instance(actuals, role, id)
            }
            Some(FunctionTarget::Dispatcher(id)) => {
                let HelperSpec::Dispatcher { arms, .. } = self.helpers[id].spec else {
                    unreachable!()
                };
                let mut refs = Refs::Pending;
                for i in 0..self.dispatch_arms[arms].len() {
                    let target = self.dispatch_arms[arms][i].target;
                    let arm = self.apply_instance(actuals, role, target);
                    refs = self.facts.origins.join(refs, arm);
                }
                refs
            }
            Some(FunctionTarget::Boxed(_)) => Refs::UNKNOWN,
            None => Refs::EMPTY,
        }
    }
}

impl<'h> Solver<'h, '_> {
    fn operands_for(&mut self, site: Site, args: Arguments<'h>) -> (Vec<Value>, Option<usize>) {
        let mut values = Vec::new();
        let mut spread = None;
        for (expr, expand) in args {
            let value = self.operand(expr);
            if !expand {
                values.push(value);
            } else if let Expr::Array(items, _) = expr {
                values.extend(items.iter().map(|item| self.operand(item)));
            } else if let TyKind::Tuple(items) = self.types.kind(value.ty) {
                for (i, ty) in self.types.ty_slice(items).to_vec().into_iter().enumerate() {
                    let refs = self.load(site, value.refs, Selector::Item(i));
                    values.push(Value { ty, refs });
                }
            } else {
                spread.get_or_insert(values.len());
                let refs = self.load(site, value.refs, Selector::Element);
                let ty = self.types.listed(value.ty).unwrap_or(Ty::DYNAMIC);
                values.push(Value { ty, refs });
            }
        }
        (values, spread)
    }

    fn apply_constructor(&mut self, class: ClassInstId, actuals: Actuals<'_>) {
        for (role, f) in self.class_insts[class].constructor_calls().enumerate() {
            self.apply_target(actuals, role, CallTarget::Method(f));
        }
    }

    pub(super) fn apply_site(
        &mut self,
        site: Site,
        index: ExprIdx,
        expr: &'h Expr,
    ) -> Option<Refs> {
        use crate::source::Callee;
        use SiteResolution::*;
        let owner = site.owner;
        let mut actuals = Actuals {
            site,
            receiver: Refs::EMPTY,
            function: Refs::EMPTY,
            reject: None,
            args: &[],
            spread: None,
        };
        if let Some(args) = hir_compat::super_arguments(expr)
            && let Some(parent) = self.instances[owner]
                .receiver
                .and_then(Receiver::class)
                .and_then(|id| self.class_insts[id].parent)
        {
            let (args, spread) = self.operands_for(site, args);
            actuals.receiver = self.receiver_refs(site);
            self.apply_constructor(
                parent,
                Actuals {
                    args: &args,
                    spread,
                    ..actuals
                },
            );
            return Some(actuals.receiver);
        }
        let resolution = self.inst_sites[owner].get(index)?.resolution?;
        match resolution {
            ClassNew(class) => {
                let args = match expr {
                    Expr::NewDynamic { args, .. } => args.as_slice(),
                    _ => crate::source::constructors::arguments(expr).ok()?.0,
                };
                let (args, spread) = self.operands_for(site, Arguments::Plain(args));
                actuals.receiver = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                self.apply_constructor(
                    class,
                    Actuals {
                        args: &args,
                        spread,
                        ..actuals
                    },
                );
                Some(actuals.receiver)
            }
            UpdateMember { get, set } => {
                let Expr::PropertyUpdate { object, .. } = expr else {
                    return None;
                };
                actuals.receiver = self.operand(object).refs;
                if let Some(get) = get {
                    self.apply_instance(actuals, 0, get);
                }
                if let Some(set) = set {
                    self.apply_instance(
                        Actuals {
                            args: &[Value::scalar(Ty::NUMBER)],
                            ..actuals
                        },
                        1,
                        set,
                    );
                }
                Some(Refs::EMPTY)
            }
            Primitive(conversions) => {
                let operands = match expr {
                    Expr::Binary { left, right, .. } | Expr::Compare { left, right, .. } => {
                        [Some(left), Some(right)]
                    }
                    Expr::Unary { operand, .. } => [Some(operand), None],
                    _ => [None, None],
                };
                for (i, target) in conversions.into_iter().enumerate() {
                    if let Some(target) = target {
                        actuals.receiver =
                            operands[i].map_or(Refs::UNKNOWN, |op| self.operand(op).refs);
                        self.apply_instance(actuals, i, target);
                    }
                }
                Some(Refs::EMPTY)
            }
            TimerStart { helper } => {
                let HelperSpec::TimerRunner {
                    schedule, cb_call, ..
                } = self.helpers[helper].spec
                else {
                    unreachable!()
                };
                let (args, _) = hir_compat::call_arguments(expr)?;
                let (callback, args) = args.split_first()?;
                let extras = args
                    .get(usize::from(schedule.has_delay)..)
                    .unwrap_or_default();
                let (args, _) = self.operands_for(site, Arguments::Plain(extras));
                actuals.function = self.operand(callback).refs;
                self.apply_target(
                    Actuals {
                        args: &args,
                        ..actuals
                    },
                    0,
                    cb_call,
                );
                Some(Refs::EMPTY)
            }
            Promise {
                plan: PromisePlan::Invoke(executor),
                ..
            } => {
                let dest = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                let (args, _) = hir_compat::call_arguments(expr)?;
                actuals.function = self.operand(args.first()?).refs;
                let handles = executor.handles.map(|h| Value {
                    ty: Ty::DYNAMIC,
                    refs: h.map_or(Refs::EMPTY, |_| dest),
                });
                self.apply_target(
                    Actuals {
                        args: &handles,
                        reject: Some(dest),
                        ..actuals
                    },
                    0,
                    executor.call,
                );
                Some(dest)
            }
            PromiseReaction { helper, .. } => {
                let HelperSpec::PromiseReaction(reaction) = self.helpers[helper].spec else {
                    unreachable!()
                };
                let SourceCall {
                    callee: Callee::Value(callee),
                    mut args,
                    ..
                } = SourceCall::of(expr)?
                else {
                    return None;
                };
                let (from, _) = hir_compat::member(callee)?;
                let promise = self.operand(from).refs;
                let dest = Refs::one(self.facts.origins.intern(Origin::Alloc(site)));
                for (i, (key, handler)) in [
                    (Selector::Fulfilled, reaction.on_fulfilled),
                    (Selector::Rejected, reaction.on_rejected),
                ]
                .into_iter()
                .enumerate()
                {
                    let refs = self.load(site, promise, key);
                    let ty = if i == 0 {
                        reaction.inner_ty
                    } else {
                        self.promise_reason(owner, reaction.promise_ty)
                    };
                    let input = Value { ty, refs };
                    let arg = if i == 0 && reaction.kind == ReactionKind::Catch {
                        None
                    } else {
                        args.next().map(|(e, _)| self.operand(e))
                    };
                    if handler.is_none()
                        || reaction.kind == ReactionKind::Finally
                        || arg.is_some_and(|v| self.types.strip_nullish(v.ty).1.is_some())
                    {
                        self.facts.store(self.types, dest, key, input);
                    }
                    if let Some((target, ret)) = handler {
                        actuals.function = arg.map_or(Refs::EMPTY, |v| v.refs);
                        let args = if reaction.kind == ReactionKind::Finally {
                            &[][..]
                        } else {
                            std::slice::from_ref(&input)
                        };
                        let mut refs = self.apply_target(
                            Actuals {
                                args,
                                reject: Some(dest),
                                ..actuals
                            },
                            i,
                            target,
                        );
                        if self.types.is_promise_ty(ret) {
                            let rejected = self.load(site, refs, Selector::Rejected);
                            self.facts.store(
                                self.types,
                                dest,
                                Selector::Rejected,
                                Value {
                                    ty: Ty::BOXED_REASON,
                                    refs: rejected,
                                },
                            );
                            refs = self.load(site, refs, Selector::Fulfilled);
                        }
                        if reaction.kind != ReactionKind::Finally {
                            self.facts.store(
                                self.types,
                                dest,
                                Selector::Fulfilled,
                                Value {
                                    ty: reaction.ret_ty,
                                    refs,
                                },
                            );
                        }
                    }
                }
                Some(dest)
            }
            ReadMember(target) => {
                let (base, _) = hir_compat::member(expr)?;
                actuals.receiver = self.operand(base).refs;
                Some(self.apply_instance(actuals, 0, target))
            }
            WriteMember(target) => {
                let (base, _, rhs) = hir_compat::member_assignment(expr)?;
                let arg = self.operand(rhs);
                actuals.receiver = self.operand(base).refs;
                self.apply_instance(
                    Actuals {
                        args: &[arg],
                        ..actuals
                    },
                    0,
                    target,
                );
                Some(arg.refs)
            }
            Call(_) | Forward { .. } | RuntimeCall { .. } | DynamicMember(Some(_)) => {
                let target = resolution.immediate_calls().next()?;
                let args = if let Some(call) = SourceCall::of(expr) {
                    if let Callee::Value(callee) = call.callee {
                        actuals.function = self.operand(callee).refs;
                        if let Some((base, key)) = hir_compat::member(callee) {
                            let receiver = self.operand(base);
                            actuals.receiver = receiver.refs;
                            if actuals.function == Refs::Pending && target.needs_value() {
                                let key = self.selector(receiver.ty, key);
                                actuals.function = self.load(site, receiver.refs, key);
                            }
                        }
                    }
                    if let Forward { apply, .. } = resolution {
                        let (receiver, args) = call.args.forwarded(apply)?;
                        actuals.function = actuals.receiver;
                        actuals.receiver = receiver.map_or(Refs::EMPTY, |e| self.operand(e).refs);
                        args
                    } else {
                        call.args
                    }
                } else if let Expr::ReflectApply {
                    func,
                    this_arg,
                    args,
                } = expr
                {
                    actuals.function = self.operand(func).refs;
                    actuals.receiver = self.operand(this_arg).refs;
                    Arguments::OneSpread(args)
                } else {
                    if let Some((base, _)) = hir_compat::member(expr) {
                        actuals.receiver = self.operand(base).refs;
                    }
                    Arguments::Plain(&[])
                };
                let (args, spread) = self.operands_for(site, args);
                Some(self.apply_target(
                    Actuals {
                        args: &args,
                        spread,
                        ..actuals
                    },
                    0,
                    target,
                ))
            }
            _ => None,
        }
    }
}
