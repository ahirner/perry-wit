//! Use the selected invocation and its evaluated operands, including implicit calls.
use super::*;

impl<'h> Solver<'h, '_> {
    fn operands_for(&mut self, site: Site, args: Arguments<'h>) -> (Vec<Value>, Option<usize>) {
        let mut values = Vec::new();
        let mut spread = None;
        for (expr, expand) in Arguments::expand(args) {
            let value = self.input_at(site, expr);
            if !expand {
                values.push(value);
            } else if let TyKind::Tuple(items) = self.types.kind(value.ty) {
                let start = values.len();
                values.extend(
                    self.types
                        .ty_slice(items)
                        .iter()
                        .copied()
                        .map(Value::scalar),
                );
                for (i, item) in values.iter_mut().skip(start).enumerate() {
                    item.origin = self.load(site, value.origin, Member(Data, Property::Item(i)));
                }
            } else {
                spread.get_or_insert(values.len());
                let element = self.types.listed(value.ty);
                let origin = match args {
                    Arguments::Spread(_) => self.iterator_item(site, value, None),
                    Arguments::OneSpread(_) if element.is_none() => {
                        self.load(site, value.origin, Member(Data, Property::Any))
                    }
                    _ => self.load(site, value.origin, Member(Data, Property::Element)),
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
            self.apply_instance(actuals, Role::Call(0), init);
        }
        if let Some(target) = constructor {
            let returned = self.apply_instance(actuals, Role::Call(1), target);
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
            demanded |= solver.facts.read_storage(site.owner, sent).1 != Ty::BOTTOM;
        });
        if !demanded {
            return;
        }
        let input = Value::dynamic(self.load(site, frame, Selector::Sent));
        self.for_origins(handler, |solver, id| {
            let Some(arm) = solver.origin_arm(id) else {
                return;
            };
            let request = Actuals {
                args: &[Value::scalar(Ty::NUMBER), input],
                function: Provenance::one(id),
                reject: Some(frame),
                ..actuals
            };
            let result = solver.apply_instance(request, Role::Call(0), solver.boxed[arm].target);
            solver.store(site.owner, frame, Selector::Step, Value::dynamic(result));
        });
    }

    fn member_origin(
        &mut self,
        site: Site,
        receiver: Value,
        key: Property,
        inherited: Option<BoxedId>,
    ) -> Provenance {
        let bases = receiver.origin;
        let own = self.property_access(site, bases, receiver, key, PropertyOp::Get);
        let Some(arm) = inherited else {
            return own;
        };
        if self
            .builtin_row(arm)
            .is_some_and(|row| row.home == Home::FunctionPrototype)
            && !self.has_property(site.owner, bases, Probe::Call(CallProbe::Known))
        {
            return own;
        }
        let method = self.facts.input(site.owner, Port::Function(arm));
        self.facts.origins.join(own, method)
    }

    pub(in crate::engine::solve::origins) fn apply_site(
        &mut self,
        site: Site,
        index: ExprIdx,
        resolution: Option<SiteResolution>,
        expr: &'h Expr,
        result: Ty,
    ) -> Option<Provenance> {
        use crate::source::{Callee, Settlement, StaticMethod};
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
                self.apply_instance(actuals, Role::Call(0), init);
            }
            return Some(actuals.receiver);
        }
        if let Expr::Await(inner, _) = expr
            && resolution.is_none()
        {
            let from = self.input_at(site, inner);
            return Some(if self.types.is_promise_ty(from.ty) {
                self.resume_value(site, from.origin, None)
            } else {
                from.origin
            });
        }
        let resolution = resolution?;
        match resolution {
            ClassValue(class, _) => {
                let (_, op) = hir_compat::class_op(expr)?;
                match op {
                    hir_compat::ClassOp::Reference | hir_compat::ClassOp::Home(_) => {
                        let home = if matches!(op, hir_compat::ClassOp::Home(false)) {
                            ClassHome::Prototype
                        } else {
                            ClassHome::Constructor
                        };
                        Some(self.class_origin(owner, self.class_insts[class].class, home))
                    }
                    hir_compat::ClassOp::Fresh {
                        statics, parent, ..
                    } => {
                        let base = self.facts.allocation(site);
                        if let Some(parent) = parent {
                            self.store(
                                owner,
                                base,
                                Selector::Prototype,
                                self.input_at(site, parent),
                            );
                        }
                        for init in statics.initializers().flatten() {
                            if let hir_compat::StaticInit::Field(key, value) = init {
                                let field = self.static_key(self.class_insts[class].class, key);
                                self.store(
                                    owner,
                                    base,
                                    Member(Data, field),
                                    self.input_at(site, value),
                                );
                            }
                        }
                        Some(base)
                    }
                    _ => None,
                }
            }
            Static(method @ (StaticMethod::Resolve(_) | StaticMethod::Reject)) => {
                let value = hir_compat::call_arguments(expr)?
                    .first()
                    .map_or_else(|| Value::scalar(Ty::VOID), |e| self.input_at(site, e));
                let key = match method {
                    StaticMethod::Resolve(Settlement::Native(_)) => return Some(value.origin),
                    StaticMethod::Resolve(Settlement::Thenable(target)) => {
                        return Some(self.apply_instance(
                            Actuals {
                                args: &[value],
                                ..actuals
                            },
                            Role::Call(0),
                            target,
                        ));
                    }
                    StaticMethod::Reject => Selector::Rejected,
                    _ => Selector::Fulfilled,
                };
                let promise = self.facts.builtin(owner, index, Home::PromisePrototype);
                self.store(owner, promise, key, value);
                Some(promise)
            }
            Static(StaticMethod::Combine(kind, plan)) => {
                let source = hir_compat::call_arguments(expr)?.first()?;
                let item = self.spread_element(site, source);
                let result = self.facts.builtin(owner, index, Home::PromisePrototype);
                let mut value = self.adopted(site, item.origin, result, plan.into());
                let output = Site::new(owner, Operation::Results(index));
                if kind == perry_mir::Combinator::All {
                    let array = self.facts.allocation(output);
                    self.store(
                        owner,
                        array,
                        Member(Data, Property::Element),
                        Value::dynamic(value),
                    );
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
                            args: &[self.input_at(site, input)],
                            ..actuals
                        },
                        Role::Call(0),
                        target,
                    );
                }
                Some(dest)
            }
            ClassNew(class) => {
                let args = crate::source::constructors::arguments(expr).ok()?.0;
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
                        actuals.receiver = operand
                            .map_or(Provenance::UNKNOWN, |op| self.input_at(site, op).origin);
                        self.apply_instance(actuals, Role::Call(i), target);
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
                    .map(|arg| self.input_at(site, arg))
                    .collect();
                actuals.function = self.input_at(site, callback).origin;
                self.defer_effects(|solver| {
                    solver.apply_target(
                        Actuals {
                            args: &args,
                            ..actuals
                        },
                        0,
                        cb_call,
                    )
                });
                Some(Provenance::EMPTY)
            }
            Generator { driver } => {
                let Expr::LinkGeneratorPrototype { obj, .. } = expr else {
                    return None;
                };
                let step = self.input_at(site, obj);
                let home = if driver.is_some() {
                    Home::AsyncGeneratorPrototype
                } else {
                    Home::GeneratorPrototype
                };
                self.read_home(owner, home);
                let frame = self.facts.builtin(owner, index, home);
                if let Some(target) = driver {
                    let requests = self.apply_instance(
                        Actuals {
                            args: &[step],
                            ..actuals
                        },
                        Role::Call(0),
                        target,
                    );
                    self.drive_frame(actuals, frame, requests);
                    self.drive_frame(actuals, step.origin, step.origin);
                } else {
                    self.drive_frame(actuals, frame, step.origin);
                }
                Some(frame)
            }
            DynamicAwait(target) => {
                let Expr::Await(inner, _) = expr else {
                    return None;
                };
                let value = self.input_at(site, inner);
                let promise = self.apply_instance(
                    Actuals {
                        args: &[value],
                        ..actuals
                    },
                    Role::Call(0),
                    target,
                );
                Some(self.resume_value(site, promise, None))
            }
            Promise { executor, .. } => {
                let dest = self.facts.builtin(owner, index, Home::PromisePrototype);
                let args = hir_compat::call_arguments(expr)?;
                actuals.function = self.input_at(site, args.first()?).origin;
                let handles = executor.handles.map(|h| {
                    Value::dynamic(match h {
                        None => Provenance::EMPTY,
                        Some(FunctionValue::Typed(_)) => dest,
                        Some(FunctionValue::Boxed(arm)) => {
                            let handle = self
                                .facts
                                .allocation(Site::new(owner, Operation::Settler(arm)));
                            self.store(owner, handle, Selector::BoundTarget, Value::dynamic(dest));
                            handle
                        }
                    })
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
            NullishReceiver => Some(Provenance::EMPTY),
            DynamicMember(inherited) => {
                let reference = hir_compat::Reference::of(expr)?;
                let receiver = self.input_at(site, reference.object);
                let key = self.property_key(site, receiver.ty, reference.key);
                if matches!(reference.access, hir_compat::Access::Read) {
                    return Some(self.member_origin(site, receiver, key, inherited));
                }
                Some(self.member_effect(site, receiver, key, reference.access, result))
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
                actuals.receiver = self.input_at(site, base).origin;
                let origin = call
                    .getter()
                    .map(|get| self.apply_instance(actuals, Role::Call(0), get));
                let arg = match access {
                    hir_compat::Access::Assign(value) => self.input_at(site, value),
                    hir_compat::Access::Update { .. } => Value::scalar(result),
                    _ => return origin,
                };
                if let Some(set) = call.setter() {
                    self.apply_instance(
                        Actuals {
                            args: &[arg],
                            ..actuals
                        },
                        Role::Call(1),
                        set,
                    );
                }
                Some(arg.origin)
            }
            Super(home) => {
                use hir_compat::SuperAccess;
                let member = hir_compat::super_member(expr)?;
                let (lookup, receiver) = match home {
                    SuperPlan::Construct => return None,
                    SuperPlan::Captured => {
                        let (home, receiver) = member.home?;
                        (
                            self.input_at(site, home).origin,
                            self.input_at(site, receiver),
                        )
                    }
                    SuperPlan::Static(id) => {
                        let constructor = self.class_origin(
                            owner,
                            self.class_insts[id].class,
                            ClassHome::Constructor,
                        );
                        (constructor, Value::dynamic(constructor))
                    }
                    SuperPlan::Instance(class) => {
                        let home = class.map_or(Provenance::UNKNOWN, |class| {
                            self.class_origin(owner, class, ClassHome::Prototype)
                        });
                        (home, Value::dynamic(self.receiver_origin(owner)))
                    }
                };
                let base = self.load(site, lookup, Selector::Prototype);
                let key = self.property_key(site, Ty::DYNAMIC, member.key);
                if let SuperAccess::Set(rhs) = member.access {
                    let value = self.input_at(site, rhs);
                    return Some(self.property_access(
                        site,
                        base,
                        receiver,
                        key,
                        PropertyOp::Set(value),
                    ));
                }
                actuals.receiver = receiver.origin;
                actuals.function = self.property_access(site, base, receiver, key, PropertyOp::Get);
                if let SuperAccess::Get = member.access {
                    return Some(actuals.function);
                }
                let (args, spread) =
                    self.operands_for(site, Arguments::Plain(member.access.arguments()));
                Some(self.apply_boxed(
                    Actuals {
                        args: &args,
                        spread,
                        ..actuals
                    },
                    0,
                    false,
                ))
            }
            Call(target) | Forward { target, .. } => {
                let args = if let Some(call) = resolution.source_call(expr) {
                    if let Callee::Value(callee) = call.callee {
                        actuals.function = self.input_at(site, callee).origin;
                        if let Some((base, key)) = hir_compat::member(callee) {
                            let receiver = self.input_at(site, base);
                            actuals.receiver = receiver.origin;
                            if actuals.function == Provenance::Pending && target.needs_value() {
                                let key = self.property_key(site, receiver.ty, key);
                                let plan = self
                                    .index
                                    .expressions
                                    .index(callee)
                                    .and_then(|id| self.inst_sites[owner].get(id))
                                    .and_then(|s| s.resolution);
                                let inherited = match plan {
                                    Some(DynamicMember(arm)) => arm,
                                    _ => None,
                                };
                                actuals.function =
                                    self.member_origin(site, receiver, key, inherited);
                            }
                        }
                    }
                    if let Callee::Static { method, .. } = call.callee
                        && target.needs_value()
                        && let Some(class) = self.referenced_class(expr)
                    {
                        let base = self.class_origin(owner, class, ClassHome::Constructor);
                        let key = Member(Data, Property::Field(self.types.intern_name(method)));
                        actuals.receiver = base;
                        actuals.function = self.load(site, base, key);
                    }
                    if let Callee::Apply { function, receiver } = call.callee {
                        actuals.function = self.input_at(site, function).origin;
                        actuals.receiver =
                            receiver.map_or(Provenance::EMPTY, |e| self.input_at(site, e).origin);
                    } else if let Callee::New { constructor, .. } = call.callee {
                        actuals.function = self.input_at(site, constructor).origin;
                        actuals.receiver = self.facts.allocation(site);
                    }
                    call.args
                } else {
                    if let Some((base, _)) = hir_compat::member(expr) {
                        actuals.receiver = self.input_at(site, base).origin;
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
