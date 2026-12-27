//! A call passes the objects of its operands to the names of the callee.
use super::*;

mod site;

use sites::Actuals;

impl<'a> Actuals<'a> {
    fn arguments(self, args: &'a [Value], spread: Option<usize>) -> Self {
        Self {
            args,
            spread,
            ..self
        }
    }

    fn inputs(self) -> impl Iterator<Item = Provenance> + 'a {
        [self.receiver, self.function]
            .into_iter()
            .chain(self.args.iter().map(|arg| arg.origin))
    }
}

impl Solver<'_, '_> {
    pub(in crate::engine::solve) fn request_call(
        &mut self,
        req: InstanceReq<'_>,
    ) -> Result<(InstanceId, Ty)> {
        let (caller, args, receiver) = (req.caller, req.args, req.receiver);
        let given = req.given;
        let target = self.request_instance(req)?;
        let Some(reader) = caller else {
            return Ok((target, Ty::BOTTOM));
        };
        let result = self.subscribed_value(reader, self.instances[target].return_loc);
        // A specialization returns the caller's own object for the parameter that names it.
        if self.types.object_of(result.ty).is_some()
            && let Provenance::Known(Members::One(id)) = result.origin
            && let Origin::Input(owner, port) = self.facts.origins.objects[id].name
            && owner == target
        {
            let callee = &self.instances[target];
            let formals = self.types.tuple_slice(callee.args);
            let pair = match (port, receiver, callee.receiver) {
                (Port::Parameter(i), ..) if given.is_some() => {
                    let i = i as usize;
                    args.get(i).copied().zip(formals.get(i).copied())
                }
                (
                    Port::Receiver,
                    Some(Receiver::Object(actual)),
                    Some(Receiver::Object(formal)),
                ) => Some((actual, formal)),
                _ => None,
            };
            if let Some((actual, formal)) = pair
                && self.types.canonical(formal) == self.types.canonical(result.ty)
            {
                return Ok((target, actual));
            }
        }
        Ok((target, result.ty))
    }

    pub(in crate::engine::solve) fn subscribed_value(
        &mut self,
        reader: InstanceId,
        loc: LocId,
    ) -> Value {
        self.facts.subscriptions.read(reader, Fact::Storage(loc));
        self.facts.values[loc]
    }

    fn propagate_rejection(
        &mut self,
        owner: InstanceId,
        target: Option<Provenance>,
        reason: Value,
    ) {
        if let Some(target) = target {
            self.store(owner, target, Selector::Rejected, reason);
        } else {
            self.raised.origin = self.facts.origins.join(self.raised.origin, reason.origin);
        }
    }

    fn resume_value(
        &mut self,
        site: Site,
        promise: Provenance,
        target: Option<Provenance>,
    ) -> Provenance {
        let reason = self.load(site, promise, Selector::Rejected);
        self.propagate_rejection(site.owner, target, Value::dynamic(reason));
        self.load(site, promise, Selector::Fulfilled)
    }

    fn adopted(
        &mut self,
        site: Site,
        source: Provenance,
        dest: Provenance,
        plan: crate::source::Settlement,
    ) -> Provenance {
        use crate::source::Settlement;
        let promise = match plan {
            Settlement::Native(_) => source,
            Settlement::Direct(_) => return source,
            Settlement::Thenable(target) => self.apply_instance(
                Actuals {
                    reject: Some(dest),
                    ..Actuals::plain(site, &[Value::dynamic(source)])
                },
                target,
            ),
        };
        self.resume_value(site, promise, Some(dest))
    }

    fn resume_step(
        &mut self,
        actuals: Actuals<'_>,
        frame: Provenance,
        input: Option<&Value>,
        kind: builtins::GeneratorKind,
    ) -> Provenance {
        let site = actuals.site;
        let sent = input.copied().unwrap_or(Value::scalar(Ty::VOID));
        self.store(site.owner, frame, Selector::Sent, sent);
        let frames = self.denoted(site.owner, frame);
        if frames.is_open() {
            self.record_effect(site.owner, Write::Reentry);
        }
        // The body that creates a frame also runs its steps.
        self.for_origins(frames, |solver, id| {
            let body = solver
                .facts
                .origins
                .owner(solver.facts.origins.objects[id].name);
            solver.record_effect(site.owner, Write::Body(body));
        });
        if kind == builtins::GeneratorKind::Sync {
            let reason = self.load(site, frame, Selector::Rejected);
            self.propagate_rejection(site.owner, actuals.reject, Value::dynamic(reason));
        }
        self.load(site, frame, Selector::Step)
    }

    pub(super) fn builtin_row(
        &self,
        arm: BoxedId,
    ) -> Option<&'static crate::engine::boundary::Builtin> {
        match self.index.view(self.boxed[arm].identity.template).kind {
            TemplateKind::Builtin(builtin) => Some(builtin),
            _ => None,
        }
    }

    fn origin_arm(&self, id: OriginId) -> Option<BoxedId> {
        match self.facts.origins.objects[id].name {
            Origin::Input(_, Port::Function(arm))
            | Origin::Alloc(Site {
                operation: Operation::Settler(arm),
                ..
            }) => Some(arm),
            _ => match self.allocation_site(id)? {
                SiteResolution::Boxed { arm, .. } => Some(arm),
                _ => None,
            },
        }
    }

    fn can_call(&mut self, reader: InstanceId, bases: Provenance) -> bool {
        let mut ids = bases.members().walk();
        while let Some(id) = ids.next(&self.facts.origins.sets) {
            if !self.facts.origins.objects[id].is_name() {
                if self.callable(id) {
                    return true;
                }
                continue;
            }
            self.facts.subscriptions.read(reader, Fact::Origin(id));
            if (self.facts).interest(id, Interest::Waiting, |o| &mut o.calls) == Interest::Ready {
                return true;
            }
        }
        false
    }

    fn callable(&self, id: OriginId) -> bool {
        self.origin_arm(id).is_some()
            || matches!(
                self.facts.origins.objects[id].name,
                Origin::Alloc(Site {
                    operation: Operation::Bound(_),
                    ..
                })
            )
    }

    fn invoke(&mut self, actuals: Actuals<'_>, role: Role) -> Provenance {
        let call = self.schedule_call(actuals, role);
        let result = self.resume_value(actuals.site, call, actuals.reject);
        if role == Role::Construct {
            self.facts.origins.join(actuals.receiver, result)
        } else {
            result
        }
    }

    pub(super) fn property_access(
        &mut self,
        site: Site,
        base: Provenance,
        receiver: Value,
        key: Property,
        op: PropertyOp,
    ) -> Provenance {
        let (part, role, value) = match op {
            PropertyOp::Get | PropertyOp::Own | PropertyOp::Copy(_) => {
                (Getter, Role::Get(key), None)
            }
            PropertyOp::Set(value) => (Setter, Role::Set(key), Some(value)),
        };
        let slot = |part| match op {
            PropertyOp::Own => Selector::Own(part, key),
            PropertyOp::Copy(_) => Selector::Enumerated(part, key),
            _ => Member(part, key),
        };
        if matches!(op, PropertyOp::Get | PropertyOp::Set(_))
            && let Property::Field(name) = key
            && self.types.name_str(name) == "__proto__"
            && !self.runs_natively(site.owner)
        {
            self.facts.flags.reads_prototype = true;
            self.facts.add_source(DynamicSource::BoxedCall);
            if let Some(parent) = value {
                self.mutate(site.owner, receiver, Selector::Prototype, parent);
            }
        }
        let accessor = slot(part);
        let parts = match op {
            PropertyOp::Copy(parts) => parts,
            _ => self
                .inspect_properties(site.owner, base, Inventory::Accessors)
                .parts(key),
        };
        let result = if parts.has(part) {
            let function = self.load(site, base, accessor);
            self.invoke(
                Actuals {
                    receiver: receiver.origin,
                    function,
                    ..Actuals::plain(site, value.as_slice())
                },
                role,
            )
        } else {
            Provenance::Pending
        };
        if let Some(value) = value {
            self.mutate(site.owner, receiver, Member(Data, key), value);
            value.origin
        } else {
            let data = self.load(site, base, slot(Data));
            self.facts.origins.join(result, data)
        }
    }

    pub(in crate::engine::solve) fn opaque_invocation(
        &mut self,
        reader: InstanceId,
        inputs: impl IntoIterator<Item = Provenance>,
    ) -> Provenance {
        for origin in inputs {
            self.expose(origin);
        }
        let unknown = Value::dynamic(Provenance::UNKNOWN);
        self.note_element_write(unknown.ty);
        self.apply_residual(reader, Selector::Reentry, unknown);
        unknown.origin
    }

    /// A call through an accessor finds the functions that a visible write installed.
    fn opaque_callee(&mut self, actuals: Actuals<'_>, role: Role) -> Provenance {
        if matches!(role, Role::Get(_) | Role::Set(_)) {
            Provenance::Pending
        } else {
            self.opaque_invocation(actuals.site.owner, actuals.inputs())
        }
    }

    /// Splits off the callees that `callable` accepts. The others are unknown code.
    fn callees(
        &mut self,
        function: Provenance,
        callable: impl Fn(&Self, OriginId) -> bool,
    ) -> (Provenance, bool) {
        let mut opaque = function.may_be_opaque();
        let mut callees = Vec::new();
        self.for_origins(function, |solver, id| {
            if callable(solver, id) {
                callees.push(Provenance::one(id));
            } else {
                opaque = true;
            }
        });
        (self.facts.origins.union(&callees), opaque)
    }

    /// A job resolves the names among the callees and runs what they stand for.
    fn schedule_call(&mut self, actuals: Actuals<'_>, role: Role) -> Provenance {
        let reader = actuals.site.owner;
        let (function, opaque) = self.callees(actuals.function, |solver, id| {
            solver.facts.origins.objects[id].is_name() || solver.callable(id)
        });
        let fallback = if opaque {
            self.opaque_callee(actuals, role)
        } else {
            Provenance::Pending
        };
        if function == Provenance::Pending {
            return fallback;
        }
        let call = self.facts.invocation(InvocationKey {
            site: actuals.site,
            role,
            arity: actuals.args.len(),
            spread: actuals.spread,
        });
        let inputs = *self.facts.origins.calls.row_at(call).1;
        self.facts.write_origin(inputs.receiver, actuals.receiver);
        for (loc, &value) in inputs.args.locations().zip(actuals.args) {
            self.facts.write_slot(self.types, loc, value);
        }
        if self.facts.values[inputs.function].origin == Provenance::Pending {
            self.worklist.insert(Reader::Callback(call));
        }
        self.facts.write_origin(inputs.function, function);
        self.record_effect(reader, Write::Call(call));
        self.facts
            .origins
            .join(fallback, Provenance::one(inputs.outcome))
    }

    /// The objects that the members of `origin` stand for.
    pub(in crate::engine::solve) fn denoted(
        &mut self,
        reader: InstanceId,
        origin: Provenance,
    ) -> Provenance {
        let mut names = Vec::new();
        let mut objects = Vec::new();
        self.for_origins(origin, |solver, id| {
            match solver.facts.origins.objects[id].denotes {
                Some(loc) => names.push(loc),
                None => objects.push(Provenance::one(id)),
            }
        });
        if names.is_empty() && !origin.is_open() {
            return origin;
        }
        if origin.is_open() {
            objects.push(Provenance::UNKNOWN);
        }
        for loc in names {
            objects.push(self.subscribed_value(reader, loc).origin);
        }
        let objects = self.facts.origins.union(&objects);
        self.facts.origins.absorb(objects)
    }

    /// Unknown code can run every function that it reaches, also through a class or an instance.
    fn open_functions(&mut self, reader: InstanceId, id: OriginId) {
        let mut arms: Vec<_> = self.origin_arm(id).into_iter().collect();
        self.class_properties(id, |solver, _, _, template| {
            (solver.facts.subscriptions).read(reader, Fact::Flag(Flag::Dynamic(template)));
            arms.extend(solver.template_uses[template].arm);
        });
        for arm in arms {
            self.facts.open_ports(self.boxed[arm].target);
            if let ArmLink::Call(call) = self.boxed[arm].link {
                self.facts.open_ports(self.boxed[call].target);
            }
        }
        let constructors: Vec<_> = match self.origin_class(id) {
            Some((class, ClassHome::Constructor)) => (self.class_insts.iter())
                .filter(|instance| instance.class == class)
                .flat_map(|instance| [instance.ctor_inst, instance.initializer])
                .flatten()
                .collect(),
            _ => Vec::new(),
        };
        for constructor in constructors {
            self.facts.open_ports(constructor);
        }
    }

    /// Passes the objects of a name on to its readers, and the writes to the name on to them.
    fn propagate_name(&mut self, id: OriginId) {
        let object = &self.facts.origins.objects[id];
        let (name, Some(denotes)) = (object.name, object.denotes) else {
            return;
        };
        let owner = self.facts.origins.owner(name);
        self.facts.subscriptions.read(owner, Fact::Origin(id));
        if matches!(name, Origin::Input(_, Port::Unknown)) {
            return self.propagate_unknown(owner, denotes);
        }
        let source = match (self.facts.origins.objects[id].feeds, name) {
            (Some(feeds), _) => self.subscribed_value(owner, feeds).origin,
            (None, Origin::Load(_, key, bases)) => {
                let bases = self.denoted(owner, Provenance::Known(bases));
                let stored = self.read_projection(owner, bases, key).0;
                // The members of a class share one variable for each capture.
                if let Selector::Capture(local) = key
                    && let Some(variable) = self.local_location(owner, local)
                {
                    let shared = self.subscribed_value(owner, variable).origin;
                    self.facts.origins.join(stored, shared)
                } else {
                    stored
                }
            }
            _ => return,
        };
        let objects = self.denoted(owner, source);
        self.facts.write_origin(denotes, objects);
        let objects = self.facts.values[denotes].origin;
        if objects == Provenance::Pending {
            return;
        }
        if self.facts.origins.objects[id].exposed {
            self.expose(objects);
        }
        if self.facts.origins.inventories.has_demands(id) {
            self.connect_demands(owner, id, objects);
        }
        if self.facts.origins.objects[id].properties == Interest::Waiting
            && self.facts.array_boundary(owner, objects)
        {
            self.facts.require_properties(id);
        }
        if self.facts.origins.objects[id].calls == Interest::Waiting
            && self.can_call(owner, objects)
        {
            self.facts.interest(id, Interest::Ready, |o| &mut o.calls);
        }
        let mut rows = Cursor::All(self.facts.origins.objects[id].slots);
        while let Some((key, slot)) = rows.entry(&self.facts.origins.slots) {
            match key {
                Selector::Lookup(probe) => {
                    if let Some(found) = self.presence(owner, objects, probe) {
                        self.facts.write(self.types, slot, found.evidence());
                    }
                }
                Selector::Reshaped(needs) => self.require_storage(objects, needs),
                _ => {
                    let value = self.subscribed_value(owner, slot);
                    self.publish_write(owner, Value::dynamic(objects), key, value);
                }
            }
        }
    }

    /// Unknown code runs the functions that it reaches and writes to every object that it reaches.
    fn propagate_unknown(&mut self, reader: InstanceId, reached: LocId) {
        let objects = self.subscribed_value(reader, reached).origin;
        self.for_origins(objects, |solver, object| {
            solver.open_functions(reader, object)
        });
        self.facts
            .subscriptions
            .read(reader, Target::Residual.fact());
        let writes = self.facts.origins.unknown_writes.clone();
        self.for_origins(objects, |solver, object| {
            for (&key, types) in &writes {
                if let Some(property) = key.reconfigured() {
                    solver.reconfigure(object, property);
                }
                for &ty in types {
                    solver.constrain_layout(object, key, ty);
                }
            }
        });
    }

    pub(in crate::engine::solve) fn evaluate_reader(&mut self, reader: Reader) -> Result<()> {
        let (owner, point) = reader.site(&self.facts.origins);
        if self.inst_superseded.contains(owner.index()) {
            return Ok(());
        }
        self.facts.pending.cancel(reader);
        self.facts.subscriptions.active_site = Some((owner, point));
        match reader {
            Reader::Body(id) => self.evaluate_instance(id)?,
            Reader::Callback(call) => self.apply_callback(call),
            Reader::Name(id) => self.propagate_name(id),
        }
        self.guards.clear();
        self.observations.clear();
        self.sync();
        self.facts.subscriptions.finish_evaluation();
        Ok(())
    }

    fn apply_callback(&mut self, call: InvocationId) {
        let (
            &InvocationKey {
                site, role, spread, ..
            },
            &inputs,
        ) = self.facts.origins.calls.row_at(call);
        let function = self.subscribed_value(site.owner, inputs.function);
        let args: Vec<_> = (inputs.args.locations())
            .map(|loc| self.subscribed_value(site.owner, loc))
            .collect();
        let out = Provenance::one(inputs.outcome);
        let actuals = Actuals {
            site,
            function: self.denoted(site.owner, function.origin),
            receiver: self.subscribed_value(site.owner, inputs.receiver).origin,
            args: &args,
            spread,
            reject: Some(out),
        };
        if actuals.function == Provenance::Pending {
            return;
        }
        // The expression that makes the call reports its effects.
        self.guards.execution = Execution::Resumed;
        let (function, opaque) = self.callees(actuals.function, |solver, id| solver.callable(id));
        let fallback = if opaque {
            self.opaque_callee(actuals, role)
        } else {
            Provenance::Pending
        };
        let known = self.invoke_known(
            Actuals {
                function,
                ..actuals
            },
            role,
        );
        let result = self.facts.origins.join(fallback, known);
        self.store(site.owner, out, Selector::Fulfilled, Value::dynamic(result));
    }

    fn invoke_known(&mut self, actuals: Actuals<'_>, role: Role) -> Provenance {
        let site = actuals.site;
        let construct = matches!(role, Role::Construct | Role::BoundConstruct);
        let mut results = Vec::new();
        let mut arms = indexmap::IndexMap::<BoxedId, Vec<Provenance>, FxBuildHasher>::default();
        let mut bindings = Vec::new();
        self.for_origins(actuals.function, |solver, id| {
            let function = Provenance::one(id);
            if let Some(arm) = solver.origin_arm(id) {
                #[cfg(test)]
                {
                    solver.facts.origins.work.targets += 1;
                }
                if solver
                    .index
                    .view(solver.boxed[arm].identity.template)
                    .generator_controls
                    .is_some()
                {
                    results.push(solver.resume_step(
                        actuals,
                        function,
                        actuals.args.get(1),
                        builtins::GeneratorKind::Sync,
                    ));
                } else {
                    arms.entry(arm).or_default().push(function);
                }
            } else {
                bindings.push(function);
            }
        });
        // Binding already flattens the target and prefix of a previous bind.
        if !bindings.is_empty() && !matches!(role, Role::BoundCall | Role::BoundConstruct) {
            let bound = self.facts.origins.union(&bindings);
            let function = self.load(site, bound, Selector::BoundTarget);
            let receiver = if construct {
                actuals.receiver
            } else {
                self.load(site, bound, Selector::This)
            };
            let prefix = self.load(site, bound, Selector::Prefix);
            let single = Value::dynamic(
                actuals
                    .args
                    .iter()
                    .fold(prefix, |a, b| self.facts.origins.join(a, b.origin)),
            );
            results.push(self.invoke(
                Actuals {
                    function,
                    receiver,
                    args: &[single],
                    spread: Some(0),
                    ..actuals
                },
                if construct {
                    Role::BoundConstruct
                } else {
                    Role::BoundCall
                },
            ));
        }
        for (arm, functions) in arms {
            let function = self.facts.origins.union(&functions);
            let arm = match self.boxed[arm].link {
                ArmLink::Call(call) if !construct => call,
                _ => arm,
            };
            results.push(self.apply_instance(
                Actuals {
                    function,
                    ..actuals
                },
                self.boxed[arm].target,
            ));
        }
        self.facts.origins.union(&results)
    }

    fn apply_target(&mut self, actuals: Actuals<'_>, target: CallTarget) -> Provenance {
        self.resolve_call(
            target,
            Provenance::Pending,
            |solver, id| solver.apply_instance(actuals, id),
            |solver, origin, arm| solver.facts.origins.join(origin, arm),
            |solver| {
                let role = if target == CallTarget::Construct {
                    Role::Construct
                } else {
                    Role::Call
                };
                solver.invoke(actuals, role)
            },
        )
        .unwrap_or(Provenance::EMPTY)
    }

    pub(in crate::engine::solve) fn apply_instance(
        &mut self,
        actuals: Actuals<'_>,
        target: InstanceId,
    ) -> Provenance {
        let site = actuals.site;
        let caller = site.owner;
        let view = self.index.view(self.instances[target].template);
        match actuals.effect(view.property_call) {
            sites::Effect::Read(key) => {
                self.record_typed_key(caller, Homes::ALL, key, MemberRead::Exact)
            }
            sites::Effect::Write(key) => self.note_protocol_write(caller, None, key),
            sites::Effect::Sources(sources) => {
                for &source in sources {
                    self.note_assignment(caller, source);
                }
            }
        }
        if let TemplateKind::Builtin(builtin) = view.kind
            && let crate::engine::boundary::BoxedBuiltin::Resume(kind, mode) = builtin.action
        {
            let input = actuals.args.first();
            let result = self.resume_step(actuals, actuals.receiver, input, kind);
            if kind == builtins::GeneratorKind::Sync
                && mode == builtins::GeneratorRequest::Return
                && let Some(&value) = input
            {
                let completed = self.iteration_result(site, value);
                return self.facts.origins.join(result, completed);
            }
            return result;
        }
        if self.instances[target].invocation.boxed() {
            for (slot, value) in self.instances[target]
                .activation
                .locations()
                .zip(actuals.args)
            {
                self.constrain_references(value.origin, self.held(slot));
            }
        }
        self.bind_ports(actuals, target);
        let result = self.subscribed_value(caller, self.instances[target].return_loc);
        let thrown = self.subscribed_value(caller, self.instances[target].throw_loc);
        if view.is_async {
            let promise = (self.facts).allocation(Site::new(
                target,
                Operation::Builtin(Home::PromisePrototype, None),
            ));
            let ty = self.awaited_type(result.ty);
            self.store(caller, promise, Selector::Fulfilled, Value { ty, ..result });
            self.store(caller, promise, Selector::Rejected, thrown);
            promise
        } else {
            self.propagate_rejection(caller, actuals.reject, thrown);
            if let TemplateKind::Settler {
                site: constructor, ..
            } = view.kind
                && let Some(body) = self.inst_sites[target]
                    .get(constructor)
                    .and_then(SiteEntry::settler)
            {
                let dest = if self.instances[target].invocation.boxed() {
                    self.load(site, actuals.function, Selector::BoundTarget)
                } else {
                    actuals.function
                };
                let value = actuals
                    .args
                    .first()
                    .copied()
                    .unwrap_or(Value::scalar(Ty::VOID));
                match body {
                    Settler::Resolve(plan) => {
                        let origin = self.adopted(site, value.origin, dest, plan);
                        self.store(
                            caller,
                            dest,
                            Selector::Fulfilled,
                            Value {
                                ty: plan.value(),
                                origin,
                            },
                        );
                    }
                    Settler::Reject(_) => self.store(caller, dest, Selector::Rejected, value),
                }
            }
            result.origin
        }
    }

    /// Feeds the names of the callee, and takes over what the callee writes.
    fn bind_ports(&mut self, actuals: Actuals<'_>, target: InstanceId) {
        let caller = actuals.site.owner;
        self.facts
            .subscriptions
            .read(caller, Fact::Interface(target));
        let mut index = 0;
        while let Some(&(port, id)) = self.facts.origins.scopes[target].ports.get(index) {
            index += 1;
            let origin = self.actual(actuals, target, port);
            if let Some(feeds) = self.facts.origins.objects[id].feeds {
                self.facts.write_origin(feeds, origin);
            }
        }
        self.record_effect(caller, Write::Body(target));
    }

    fn actual(&mut self, actuals: Actuals<'_>, target: InstanceId, port: Port) -> Provenance {
        let caller = actuals.site.owner;
        let supplied = |first: u32| {
            actuals
                .spread
                .map_or(first as usize, |s| s.min(first as usize))
        };
        match port {
            Port::Pack(pack) => {
                let first = match pack {
                    ArgumentPack::All => 0,
                    ArgumentPack::Rest { first, .. } => first,
                };
                let base = (self.facts).allocation(Site::new(target, Operation::Pack(pack)));
                for &arg in actuals.args.iter().skip(supplied(first)) {
                    self.store(caller, base, Member(Data, Property::Element), arg);
                }
                base
            }
            Port::Parameter(i) => match actuals.spread {
                Some(start) if start <= i as usize => {
                    let rest = actuals.args.iter().skip(start).map(|arg| &arg.origin);
                    let rest = self.facts.origins.union(rest);
                    self.facts.origins.join(Provenance::EMPTY, rest)
                }
                _ => match actuals.args.get(i as usize) {
                    Some(value) => value.origin,
                    None if matches!(actuals.site.operation, Operation::Generated(..)) => {
                        Provenance::UNKNOWN
                    }
                    None => Provenance::EMPTY,
                },
            },
            Port::Receiver => {
                if (self.index.view(self.instances[target].template)).captures_this {
                    self.load(actuals.site, actuals.function, Selector::This)
                } else {
                    actuals.receiver
                }
            }
            Port::Binding(local) => {
                if matches!(actuals.function, Provenance::Pending | Provenance::EMPTY) {
                    self.binding_origin(caller, local)
                } else {
                    self.load(actuals.site, actuals.function, Selector::Binding(local))
                }
            }
            Port::Global | Port::Class(..) | Port::Function(_) | Port::Unknown => Provenance::EMPTY,
        }
    }
}
