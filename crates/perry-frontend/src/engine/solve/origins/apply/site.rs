//! Use the selected invocation and its evaluated operands, including implicit calls.
use super::*;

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
                for (i, &ty) in self.types.ty_slice(items).iter().enumerate() {
                    let origin = self.facts.load(
                        &mut self.subscriptions,
                        site.owner,
                        site,
                        value.origin,
                        Selector::Item(i),
                    );
                    values.push(Value { ty, origin });
                }
            } else {
                spread.get_or_insert(values.len());
                let origin = self.load(site, value.origin, Selector::Element);
                let ty = self.types.listed(value.ty).unwrap_or(Ty::DYNAMIC);
                values.push(Value { ty, origin });
            }
        }
        (values, spread)
    }

    fn apply_constructor(&mut self, class: ClassInstId, actuals: Actuals<'_>) {
        let instance = &self.class_insts[class];
        let (initializer, constructor, parent) =
            (instance.initializer, instance.ctor_inst, instance.parent);
        if constructor.is_none()
            && let Some(parent) = parent
        {
            self.apply_constructor(parent, actuals);
        }
        // The prototype dispatcher is registered for later use. Only the
        // initializer and constructor execute here.
        for (role, target) in [initializer, constructor].into_iter().enumerate() {
            if let Some(target) = target {
                self.apply_instance(actuals, role, target);
            }
        }
    }

    pub(in crate::engine::solve::origins) fn apply_site(
        &mut self,
        site: Site,
        resolution: Option<SiteResolution>,
        expr: &'h Expr,
    ) -> Option<Provenance> {
        use crate::source::Callee;
        use SiteResolution::*;
        let owner = site.owner;
        let mut actuals = Actuals {
            site,
            receiver: Provenance::EMPTY,
            function: Provenance::EMPTY,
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
            actuals.receiver = self.facts.input(owner, Port::Receiver);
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
        let resolution = resolution?;
        match resolution {
            ClassNew(class) => {
                let args = match expr {
                    Expr::NewDynamic { args, .. } => args.as_slice(),
                    _ => crate::source::constructors::arguments(expr).ok()?.0,
                };
                let (args, spread) = self.operands_for(site, Arguments::Plain(args));
                actuals.receiver = self.facts.allocation(site);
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
                actuals.receiver = self.operand(object).origin;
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
                Some(Provenance::EMPTY)
            }
            Primitive(conversions) => {
                let operands = match expr {
                    Expr::Binary { left, right, .. } | Expr::Compare { left, right, .. } => {
                        [Some(left), Some(right)]
                    }
                    Expr::Unary { operand, .. } => [Some(operand), None],
                    _ => [None, None],
                };
                for (i, (target, operand)) in conversions.into_iter().zip(operands).enumerate() {
                    if let Some(target) = target {
                        actuals.receiver =
                            operand.map_or(Provenance::UNKNOWN, |op| self.operand(op).origin);
                        self.apply_instance(actuals, i, target);
                    }
                }
                Some(Provenance::EMPTY)
            }
            TimerStart { helper } => {
                let TimerRunner {
                    schedule, cb_call, ..
                } = self.helpers.timers[helper];
                let (args, _) = hir_compat::call_arguments(expr)?;
                let (callback, args) = args.split_first()?;
                let args: Vec<_> = args
                    .iter()
                    .skip(usize::from(schedule.has_delay))
                    .map(|arg| self.operand(arg))
                    .collect();
                actuals.function = self.operand(callback).origin;
                self.apply_target(
                    Actuals {
                        args: &args,
                        ..actuals
                    },
                    0,
                    cb_call,
                );
                Some(Provenance::EMPTY)
            }
            Promise {
                plan: PromisePlan::Invoke(executor),
                ..
            } => {
                let dest = self.facts.allocation(site);
                let (args, _) = hir_compat::call_arguments(expr)?;
                actuals.function = self.operand(args.first()?).origin;
                let handles = executor
                    .handles
                    .map(|h| Value::dynamic(h.map_or(Provenance::EMPTY, |_| dest)));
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
                let reaction = self.helpers.reactions[helper];
                let SourceCall {
                    callee: Callee::Value(callee),
                    mut args,
                    ..
                } = SourceCall::of(expr)?
                else {
                    return None;
                };
                let (from, _) = hir_compat::member(callee)?;
                let promise = self.operand(from).origin;
                let dest = self.facts.allocation(site);
                for (i, (key, handler)) in [
                    (Selector::Fulfilled, reaction.on_fulfilled),
                    (Selector::Rejected, reaction.on_rejected),
                ]
                .into_iter()
                .enumerate()
                {
                    let origin = self.load(site, promise, key);
                    let ty = if i == 0 {
                        reaction.inner_ty
                    } else {
                        self.promise_reason(owner, reaction.promise_ty)
                    };
                    let input = Value { ty, origin };
                    let arg = if i == 0 && reaction.kind == ReactionKind::Catch {
                        None
                    } else {
                        args.next().map(|(e, _)| self.operand(e))
                    };
                    if handler.is_none()
                        || reaction.kind == ReactionKind::Finally
                        || arg.is_some_and(|v| self.types.strip_nullish(v.ty).1.is_some())
                    {
                        self.store(owner, dest, key, input);
                    }
                    if let Some((target, ret)) = handler {
                        actuals.function = arg.map_or(Provenance::EMPTY, |v| v.origin);
                        let args = if reaction.kind == ReactionKind::Finally {
                            &[][..]
                        } else {
                            std::slice::from_ref(&input)
                        };
                        let mut origin = self.apply_target(
                            Actuals {
                                args,
                                reject: Some(dest),
                                ..actuals
                            },
                            i,
                            target,
                        );
                        if self.types.is_promise_ty(ret) {
                            let rejected = self.load(site, origin, Selector::Rejected);
                            self.store(
                                owner,
                                dest,
                                Selector::Rejected,
                                Value {
                                    ty: Ty::BOXED_REASON,
                                    origin: rejected,
                                },
                            );
                            origin = self.load(site, origin, Selector::Fulfilled);
                        }
                        if reaction.kind != ReactionKind::Finally {
                            self.store(
                                owner,
                                dest,
                                Selector::Fulfilled,
                                Value {
                                    ty: reaction.ret_ty,
                                    origin,
                                },
                            );
                        }
                    }
                }
                Some(dest)
            }
            DynamicMember(None) => {
                let (base, key, value) =
                    if let Some((base, key, value)) = hir_compat::member_assignment(expr) {
                        (base, key, Some(self.operand(value)))
                    } else {
                        let (base, key) = hir_compat::member(expr)?;
                        (base, key, None)
                    };
                let name = key.name()?;
                let receiver = self.operand(base);
                let kind = if value.is_some() {
                    MemberKind::Setter
                } else {
                    MemberKind::Getter
                };
                let mut origin = Provenance::Pending;
                let mut matched = false;
                self.for_origins(receiver.origin, |solver, id| {
                    let Some(ClassNew(class)) = solver.allocation_site(id) else {
                        return;
                    };
                    let Some(arm) = solver
                        .index
                        .ancestry(solver.class_insts[class].class)
                        .find(|&cid| {
                            solver
                                .index
                                .class(cid)
                                .members
                                .iter()
                                .any(|&(key, _, _)| key == name)
                        })
                        .and_then(|cid| solver.index.prototype_member(cid, name, kind))
                        .and_then(|template| solver.boxed_templates[template])
                    else {
                        return;
                    };
                    let result = solver.apply_instance(
                        Actuals {
                            receiver: Provenance::one(id),
                            args: value.as_slice(),
                            ..actuals
                        },
                        0,
                        solver.boxed[arm].target,
                    );
                    origin = solver.facts.origins.join(origin, result);
                    matched = true;
                });
                if !matched {
                    return None;
                }
                if receiver.origin.is_open()
                    || matches!(receiver.origin, Provenance::Known(Members::Set(_)))
                {
                    let key = self.selector(receiver.ty, key);
                    if let Some(v) = value {
                        self.store(site.owner, receiver.origin, key, v);
                    } else {
                        let data = self.load(site, receiver.origin, key);
                        origin = self.facts.origins.join(origin, data);
                    }
                }
                Some(value.map_or(origin, |v| v.origin))
            }
            ReadMember(target) => {
                let (base, _) = hir_compat::member(expr)?;
                actuals.receiver = self.operand(base).origin;
                Some(self.apply_instance(actuals, 0, target))
            }
            WriteMember(target) => {
                let (base, _, rhs) = hir_compat::member_assignment(expr)?;
                let arg = self.operand(rhs);
                actuals.receiver = self.operand(base).origin;
                self.apply_instance(
                    Actuals {
                        args: &[arg],
                        ..actuals
                    },
                    0,
                    target,
                );
                Some(arg.origin)
            }
            Call(_) | Forward { .. } | RuntimeCall { .. } | DynamicMember(Some(_)) => {
                let target = resolution.immediate_calls().next()?;
                let args = if let Some(call) = SourceCall::of(expr) {
                    if let Callee::Value(callee) = call.callee {
                        actuals.function = self.operand(callee).origin;
                        if let Some((base, key)) = hir_compat::member(callee) {
                            let receiver = self.operand(base);
                            actuals.receiver = receiver.origin;
                            if actuals.function == Provenance::Pending && target.needs_value() {
                                let key = self.selector(receiver.ty, key);
                                actuals.function = self.load(site, receiver.origin, key);
                            }
                        }
                    }
                    if let Forward { apply, .. } = resolution {
                        let (receiver, args) = call.args.forwarded(apply)?;
                        actuals.function = actuals.receiver;
                        actuals.receiver =
                            receiver.map_or(Provenance::EMPTY, |e| self.operand(e).origin);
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
                    actuals.function = self.operand(func).origin;
                    actuals.receiver = self.operand(this_arg).origin;
                    Arguments::OneSpread(args)
                } else {
                    if let Some((base, _)) = hir_compat::member(expr) {
                        actuals.receiver = self.operand(base).origin;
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
