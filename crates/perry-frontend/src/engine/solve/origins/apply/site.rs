//! Use the selected invocation and its evaluated operands, including implicit calls.
use super::*;

impl<'h> Solver<'h, '_> {
    fn operands_for(&mut self, site: Site, args: Arguments<'h>) -> (Vec<Value>, Option<usize>) {
        let mut values = Vec::new();
        let mut spread = None;
        for (expr, expand) in Arguments::expand(args) {
            let value = self.operand(expr);
            if !expand {
                values.push(value);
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
                let element = self.types.listed(value.ty);
                let origin = match args {
                    Arguments::Spread(_) => self.iterator_item(site, value, None),
                    Arguments::OneSpread(_) if element.is_none() => {
                        self.load(site, value.origin, Selector::Any)
                    }
                    _ => self.load(site, value.origin, Selector::Element),
                };
                let ty = element.unwrap_or(Ty::DYNAMIC);
                values.push(Value { ty, origin });
            }
        }
        (values, spread)
    }

    fn apply_constructor(&mut self, class: ClassInstId, mut actuals: Actuals<'_>) -> Provenance {
        let instance = &self.class_insts[class];
        let (initializer, constructor, parent) =
            (instance.initializer, instance.ctor_inst, instance.parent);
        if constructor.is_none()
            && let Some(parent) = parent
        {
            actuals.receiver = self.apply_constructor(parent, actuals);
        }
        // A derived constructor with a body initializes its fields at the super call.
        if (parent.is_none() || constructor.is_none())
            && let Some(init) = initializer
        {
            self.apply_instance(actuals, 0, init);
        }
        if let Some(target) = constructor {
            let returned = self.apply_instance(actuals, 1, target);
            self.facts.origins.join(actuals.receiver, returned)
        } else {
            actuals.receiver
        }
    }

    /// Re-evaluate the step in its defining frame. A shared request driver
    /// sees the callback protocol, never the union of every generator body.
    fn drive_frame(&mut self, actuals: Actuals<'_>, frame: Provenance, handler: Provenance) {
        let site = actuals.site;
        let mut demanded = false;
        self.for_origins(frame, |solver, id| {
            let sent = solver.facts.slot(Target::Named(id), Selector::Sent);
            demanded |= solver.read_loc(sent, site.owner) != Ty::BOTTOM;
        });
        if !demanded {
            return;
        }
        let input = Value::dynamic(self.load(site, frame, Selector::Sent));
        self.method_candidates(site.owner, handler, |solver, id, code| {
            let Code::Arm(arm) = code else {
                return;
            };
            let request = Actuals {
                args: &[Value::scalar(Ty::NUMBER), input],
                function: Provenance::one(id),
                reject: Some(frame),
                ..actuals
            };
            let result = solver.apply_instance(request, 0, solver.boxed[arm].target);
            solver.store(site.owner, frame, Selector::Step, Value::dynamic(result));
        });
    }

    fn member_origin(
        &mut self,
        site: Site,
        bases: Provenance,
        key: Selector,
        inherited: Option<BoxedId>,
    ) -> Provenance {
        let own = self.load(site, bases, key);
        let Some(arm) = inherited else {
            return own;
        };
        let code = Code::Arm(arm);
        if self.builtin_home(code) == Some(Home::FunctionPrototype) {
            let mut possible = false;
            self.method_candidates(site.owner, bases, |_, _, _| possible = true);
            if !possible {
                return own;
            }
        }
        let method = self.facts.input(site.owner, Port::Function(code));
        self.facts.origins.join(own, method)
    }

    fn resume_value(&mut self, site: Site, promise: Provenance) -> Provenance {
        let reason = self.load(site, promise, Selector::Rejected);
        self.raised.origin = self.facts.origins.join(self.raised.origin, reason);
        self.load(site, promise, Selector::Fulfilled)
    }

    pub(in crate::engine::solve::origins) fn apply_site(
        &mut self,
        site: Site,
        resolution: Option<SiteResolution>,
        expr: &'h Expr,
        result: Ty,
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
            && let Some(class) = self.instances[owner].receiver.and_then(Receiver::class)
            && let Some(parent) = self.class_insts[class].parent
        {
            let (args, spread) = self.operands_for(site, args);
            actuals.receiver = self.facts.input(owner, Port::Receiver);
            actuals.receiver = self.apply_constructor(
                parent,
                Actuals {
                    args: &args,
                    spread,
                    ..actuals
                },
            );
            self.facts
                .write_origin(self.instances[owner].return_loc, actuals.receiver);
            if let Some(init) = self.class_insts[class].initializer {
                self.apply_instance(actuals, 0, init);
            }
            return Some(actuals.receiver);
        }
        if let Expr::Await(inner, _) = expr
            && matches!(
                resolution,
                None | Some(Promise {
                    plan: PromisePlan::AwaitValue,
                    ..
                })
            )
        {
            let from = self.operand(inner);
            return Some(if self.types.is_promise_ty(from.ty) {
                self.resume_value(site, from.origin)
            } else {
                from.origin
            });
        }
        let resolution = resolution?;
        match resolution {
            Static(crate::source::StaticMethod::Combine(kind, plan)) => {
                let Operation::Expression(index) = site.operation else {
                    return None;
                };
                let source = hir_compat::call_arguments(expr)?.first()?;
                let item = self.spread_element(site, source);
                let result = self.facts.allocation(site);
                let promise = match plan {
                    crate::source::Settlement::Thenable(target) => self.apply_instance(
                        Actuals {
                            args: &[item],
                            ..actuals
                        },
                        0,
                        target,
                    ),
                    crate::source::Settlement::Direct(_) => item.origin,
                };
                let reason = self.load(site, promise, Selector::Rejected);
                self.store(owner, result, Selector::Rejected, Value::dynamic(reason));
                let mut value = self.load(site, promise, Selector::Fulfilled);
                if matches!(plan, crate::source::Settlement::Direct(_))
                    && !self.types.kind(item.ty).is_promise()
                {
                    value = self.facts.origins.join(item.origin, value);
                }
                if kind == perry_mir::Combinator::All {
                    let array = self
                        .facts
                        .allocation(Site::new(owner, Operation::Results(index)));
                    self.store(owner, array, Selector::Element, Value::dynamic(value));
                    value = array;
                }
                self.store(owner, result, Selector::Fulfilled, Value::dynamic(value));
                Some(result)
            }
            CollectionNew(_, init) => {
                let dest = self.facts.allocation(site);
                if let CollectionInit::Populate(target) = init {
                    let input = hir_compat::call_arguments(expr)?.first()?;
                    self.apply_instance(
                        Actuals {
                            receiver: dest,
                            args: &[self.operand(input)],
                            ..actuals
                        },
                        0,
                        target,
                    );
                }
                Some(dest)
            }
            ClassNew(class) => {
                let args = match expr {
                    Expr::NewDynamic { args, .. } => args.as_slice(),
                    _ => crate::source::constructors::arguments(expr).ok()?.0,
                };
                let (args, spread) = self.operands_for(site, Arguments::Plain(args));
                actuals.receiver = self.facts.allocation(site);
                Some(self.apply_constructor(
                    class,
                    Actuals {
                        args: &args,
                        spread,
                        ..actuals
                    },
                ))
            }
            Primitive { conversions, .. } => {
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
                let args = hir_compat::call_arguments(expr)?;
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
            Generator { driver } => {
                let Expr::LinkGeneratorPrototype { obj, .. } = expr else {
                    return None;
                };
                let step = self.operand(obj);
                let frame = self.facts.allocation(site);
                if let Some(target) = driver {
                    let requests = self.apply_instance(
                        Actuals {
                            args: &[step],
                            ..actuals
                        },
                        0,
                        target,
                    );
                    self.drive_frame(actuals, frame, requests);
                    self.drive_frame(actuals, step.origin, step.origin);
                } else {
                    self.drive_frame(actuals, frame, step.origin);
                }
                Some(frame)
            }
            Promise {
                plan: PromisePlan::DynamicAwait(target),
                ..
            } => {
                let Expr::Await(inner, _) = expr else {
                    return None;
                };
                let value = self.operand(inner);
                let promise = self.apply_instance(
                    Actuals {
                        args: &[value],
                        ..actuals
                    },
                    0,
                    target,
                );
                Some(self.resume_value(site, promise))
            }
            Promise {
                plan: PromisePlan::Invoke(executor),
                ..
            } => {
                let dest = self.facts.allocation(site);
                if let Expr::Await(thenable, _) = expr {
                    actuals.receiver = self.operand(thenable).origin;
                    let key = Selector::Field(self.types.intern_name("then"));
                    actuals.function = self.load(site, actuals.receiver, key);
                } else {
                    let args = hir_compat::call_arguments(expr)?;
                    actuals.function = self.operand(args.first()?).origin;
                }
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
                Some(if matches!(expr, Expr::Await(..)) {
                    self.resume_value(site, dest)
                } else {
                    dest
                })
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
            NullishReceiver => Some(Provenance::EMPTY),
            DynamicMember(MemberPlan::Builtin(arm)) => {
                let (base, key) = hir_compat::member(expr)?;
                let receiver = self.operand(base);
                let key = self.selector(receiver.ty, key);
                Some(self.member_origin(site, receiver.origin, key, Some(arm)))
            }
            DynamicMember(MemberPlan::Property) => {
                let reference = hir_compat::Reference::of(expr)?;
                let name = reference.key.name()?;
                let receiver = self.operand(reference.object);
                let (kind, value) = match reference.access {
                    hir_compat::Access::Read => (MemberKind::Getter, None),
                    hir_compat::Access::Assign(value) => {
                        (MemberKind::Setter, Some(self.operand(value)))
                    }
                    _ => return None,
                };
                let mut origin = Provenance::Pending;
                let mut matched = false;
                self.for_origins(receiver.origin, |solver, id| {
                    let Some(ClassNew(class)) = solver.allocation_site(id) else {
                        return;
                    };
                    let Some(arm) = solver
                        .index
                        .prototype_member(solver.class_insts[class].class, name, kind)
                        .and_then(|template| solver.template_uses[template].arm)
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
                    let key = self.selector(receiver.ty, reference.key);
                    if let Some(v) = value {
                        self.store(site.owner, receiver.origin, key, v);
                    } else {
                        let data = self.load(site, receiver.origin, key);
                        origin = self.facts.origins.join(origin, data);
                    }
                }
                Some(value.map_or(origin, |v| v.origin))
            }
            Accessor(call) => {
                let (base, access) = match expr {
                    Expr::StringCoerce(inner) | Expr::TemplateStringCoerce(inner) => {
                        (inner.as_ref(), hir_compat::Access::Read)
                    }
                    _ => {
                        let reference = hir_compat::Reference::of(expr)?;
                        (reference.object, reference.access)
                    }
                };
                actuals.receiver = self.operand(base).origin;
                let origin = call
                    .getter()
                    .map(|get| self.apply_instance(actuals, 0, get));
                let arg = match access {
                    hir_compat::Access::Assign(value) => self.operand(value),
                    hir_compat::Access::Update { .. } => Value::scalar(result),
                    _ => return origin,
                };
                if let Some(set) = call.setter() {
                    self.apply_instance(
                        Actuals {
                            args: &[arg],
                            ..actuals
                        },
                        1,
                        set,
                    );
                }
                Some(arg.origin)
            }
            Call(_) | Forward { .. } | RuntimeCall { .. } | DynamicMember(MemberPlan::Dispatch) => {
                let target = resolution.immediate_calls().next()?;
                let args = if let Some(call) = resolution.source_call(expr) {
                    if let Callee::Value(callee) = call.callee {
                        actuals.function = self.operand(callee).origin;
                        if let Some((base, key)) = hir_compat::member(callee) {
                            let receiver = self.operand(base);
                            actuals.receiver = receiver.origin;
                            if actuals.function == Provenance::Pending && target.needs_value() {
                                let key = self.selector(receiver.ty, key);
                                let plan = self
                                    .index
                                    .expressions
                                    .index(callee)
                                    .and_then(|id| self.inst_sites[owner].get(id))
                                    .and_then(|s| s.resolution);
                                let inherited = match plan {
                                    Some(DynamicMember(MemberPlan::Builtin(arm))) => Some(arm),
                                    _ => None,
                                };
                                actuals.function =
                                    self.member_origin(site, receiver.origin, key, inherited);
                            }
                        }
                    }
                    if let Callee::Apply { function, receiver } = call.callee {
                        actuals.function = self.operand(function).origin;
                        actuals.receiver =
                            receiver.map_or(Provenance::EMPTY, |e| self.operand(e).origin);
                    } else if let Callee::New { constructor, .. } = call.callee {
                        actuals.function = self.operand(constructor).origin;
                        actuals.receiver = self.facts.allocation(site);
                    }
                    call.args
                } else if let Some(member) = hir_compat::super_member(expr) {
                    actuals.receiver = match member.home {
                        Some((_, receiver)) => self.operand(receiver).origin,
                        None => self.receiver_origin(owner),
                    };
                    Arguments::Plain(member.access.arguments())
                } else {
                    if let Some((base, _)) = hir_compat::member(expr) {
                        actuals.receiver = self.operand(base).origin;
                    }
                    Arguments::Plain(&[])
                };
                let (args, spread) = self.operands_for(site, args);
                let origin = self.apply_target(
                    Actuals {
                        args: &args,
                        spread,
                        ..actuals
                    },
                    0,
                    target,
                );
                Some(origin)
            }
            _ => None,
        }
    }
}
