//! Instantiate the reachable part of an instance's graph at an executing call.
//! Code lookup, including looking up a witness, never imports a store.
use super::*;

mod import;
mod site;
use import::Application;
pub(super) use import::{Substitutions, Transfers};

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

enum Callee {
    Local,
    Supplied,
}

impl Origins {
    fn has_no_transfer(&self, id: OriginId) -> bool {
        let object = &self.objects[id];
        object.slots.is_none()
            && !object.visibility.exposed()
            && object.properties != Interest::Waiting
            && !object.calls.contains(&Interest::Waiting)
            && !self.inventories.has_demands(id)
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
        let (result, _) = self.subscribed_value(reader, self.instances[target].return_loc);
        // A shared specialization constrains the layout of all its inputs. An
        // array it returns unchanged still has this caller's element storage.
        if self.types.kind(result.ty).is_array_cell()
            && let Provenance::Known(Members::One(id)) = result.origin
            && let Origin::Input(owner, port) = self.facts.origins.objects[id].name
            && owner == target
        {
            let callee = &self.instances[target];
            let actual = match (port, receiver) {
                (Port::Parameter(i), _) if given.is_some() => args.get(i as usize).copied(),
                (Port::Receiver, Some(Receiver::Object(ty)))
                    if !self.index.view(callee.template).captures_this =>
                {
                    Some(ty)
                }
                _ => None,
            };
            if let Some(ty) = actual
                && self.types.kind(ty).is_array_cell()
            {
                self.require_layout(result.ty, ty);
                return Ok((target, ty));
            }
        }
        Ok((target, result.ty))
    }

    pub(in crate::engine::solve) fn subscribed_value(
        &mut self,
        reader: InstanceId,
        loc: LocId,
    ) -> (Value, Delivery) {
        let delivery = self.facts.subscriptions.read(reader, Fact::Storage(loc));
        (self.facts.values[loc], delivery)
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
                Role::Call(0),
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

    fn can_call(&mut self, reader: InstanceId, bases: Provenance, probe: CallProbe) -> bool {
        if probe == CallProbe::Opaque && bases.may_be_opaque() {
            return true;
        }
        let mut ids = bases.members().walk();
        while let Some(id) = ids.next(&self.facts.origins.sets) {
            if self.call_target(reader, id, probe).is_some() {
                return true;
            }
        }
        false
    }

    fn call_target(
        &mut self,
        reader: InstanceId,
        id: OriginId,
        probe: CallProbe,
    ) -> Option<Callee> {
        let local = match self.facts.origins.objects[id].name {
            Origin::Alloc(Site {
                operation: Operation::Bound(_),
                ..
            }) => true,
            Origin::Alloc(_) | Origin::Input(_, Port::Function(_)) => self.origin_arm(id).is_some(),
            _ => {
                let facts = &mut self.facts;
                if facts.interest(id, Interest::Waiting, |o| &mut o.calls[probe as usize])
                    == Interest::Ready
                {
                    return Some(Callee::Supplied);
                }
                facts.subscriptions.read(reader, Fact::Origin(id));
                if !self.instances[reader].hosted {
                    return None;
                }
                false
            }
        };
        (local == (probe == CallProbe::Known)).then_some(Callee::Local)
    }

    fn invoke(&mut self, actuals: Actuals<'_>, role: Role) -> Provenance {
        let call = self.defer_call(actuals, role);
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

    // A concrete function runs in this body. A symbolic one waits for the
    // caller that supplies it, along with its receiver and argument origins.
    fn defer_call(&mut self, actuals: Actuals<'_>, role: Role) -> Provenance {
        let mut later = Vec::new();
        let mut known = Vec::new();
        let reader = actuals.site.owner;
        let explicit = !matches!(role, Role::Get(_) | Role::Set(_));
        let mut opaque = actuals.function.may_be_opaque();
        self.for_origins(actuals.function, |solver, id| {
            match solver.call_target(reader, id, CallProbe::Known) {
                Some(Callee::Local) => known.push(Provenance::one(id)),
                Some(Callee::Supplied) => later.push(Provenance::one(id)),
                None => {}
            }
            if explicit && !opaque {
                opaque = solver.call_target(reader, id, CallProbe::Opaque).is_some();
            }
        });
        let fallback = if explicit && opaque {
            self.opaque_invocation(reader, actuals.inputs())
        } else {
            Provenance::Pending
        };
        if known.is_empty() && later.is_empty() {
            return fallback;
        }
        let key = InvocationKey {
            site: actuals.site,
            role,
            arity: actuals.args.len(),
            spread: actuals.spread,
        };
        let call = self.facts.invocation(key);
        let inputs = *self.facts.origins.calls.row_at(call).1;
        let id = inputs.outcome;
        if !later.is_empty() {
            self.record_effect(actuals.site.owner, Write::Reentry);
            // A callback supplied by the caller can add keys or replace values
            // on its inputs. Keep the read with the body that supplies the call
            // or the allocation. Replaying a call does not expose a new object.
            for origin in actuals.inputs() {
                self.for_origins(origin, |solver, b| {
                    if let Origin::Alloc(site) = solver.facts.origins.objects[b].name
                        && (actuals.site.context.is_none() || site.context.is_none())
                    {
                        solver.record_timing(Fact::Origin(b));
                    }
                });
            }
            let deferred = self.facts.origins.union(&later);
            self.facts.publish(id);
            self.record_timing(Fact::Storage(inputs.deferred));
            self.facts.write_origin(inputs.deferred, deferred);
        }
        self.facts.write_origin(inputs.receiver, actuals.receiver);
        for (loc, &value) in inputs.args.locations().zip(actuals.args) {
            self.facts.write_slot(self.types, loc, value);
        }
        if !known.is_empty() {
            let known = self.facts.origins.union(&known);
            self.record_timing(Fact::Storage(inputs.known));
            if self.facts.values[inputs.known].origin == Provenance::Pending {
                self.worklist.insert(Reader::Callback(call));
            }
            self.facts.write_origin(inputs.known, known);
            self.record_effect(reader, Write::Call(call));
        }
        self.facts.origins.join(fallback, Provenance::one(id))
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
            Reader::Callback(call) => {
                self.apply_callback(call, None);
            }
        }
        self.guards.clear();
        self.observations.clear();
        self.facts.subscriptions.finish_evaluation();
        Ok(())
    }

    fn apply_callback(
        &mut self,
        call: InvocationId,
        caller: Option<&Application<'_>>,
    ) -> Provenance {
        let (
            &InvocationKey {
                mut site,
                mut role,
                spread,
                ..
            },
            &inputs,
        ) = self.facts.origins.calls.row_at(call);
        let slot = if caller.is_some() {
            inputs.deferred
        } else {
            inputs.known
        };
        let mut read = |loc| match caller {
            Some(app) => self.import_value(app, loc),
            None => self.subscribed_value(site.owner, loc),
        };
        let (function, delivery) = read(slot);
        let function = function.origin;
        if function == Provenance::Pending {
            return function;
        }
        let receiver = read(inputs.receiver).0.origin;
        let args = inputs
            .args
            .locations()
            .map(|loc| read(loc).0)
            .collect::<Vec<_>>();
        let out = Provenance::one(inputs.outcome);
        if let Some(app) = caller {
            site = Site {
                owner: app.actuals.site.owner,
                ..site.import(app.read_edge)
            };
            if let Role::Get(key) | Role::Set(key) = &mut role {
                *key = key.import_property(self.types, self.ctx, app.actuals);
            }
        }
        let actuals = Actuals {
            site,
            function,
            receiver,
            args: &args,
            spread,
            reject: caller.is_none().then_some(out),
        };
        if caller.is_some() {
            return self.import_effect(delivery, |solver| solver.defer_call(actuals, role));
        }
        self.guards.execution = if delivery.can_change(Execution::Initial) {
            Execution::Initial
        } else {
            Execution::Resumed
        };
        let result = self.invoke_known(actuals, role);
        self.store(site.owner, out, Selector::Fulfilled, Value::dynamic(result));
        out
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
                role,
                self.boxed[arm].target,
            ));
        }
        self.facts.origins.union(&results)
    }

    fn apply_target(&mut self, actuals: Actuals<'_>, target: CallTarget) -> Provenance {
        self.resolve_call(
            target,
            Provenance::Pending,
            |solver, id| solver.apply_instance(actuals, Role::Call(0), id),
            |solver, origin, arm| solver.facts.origins.join(origin, arm),
            |solver| {
                let role = if target == CallTarget::Construct {
                    Role::Construct
                } else {
                    Role::Call(0)
                };
                solver.invoke(actuals, role)
            },
        )
        .unwrap_or(Provenance::EMPTY)
    }

    pub(in crate::engine::solve) fn apply_instance(
        &mut self,
        actuals: Actuals<'_>,
        role: Role,
        target: InstanceId,
    ) -> Provenance {
        let site = actuals.site;
        let caller = site.owner;
        let view = self.index.view(self.instances[target].template);
        let (key, effect) = actuals.resolve(role, view.property_call);
        match effect {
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
        let edges = &mut self.facts.origins.edges;
        let edge = edges.insert(key);
        // Recursive projections join their growing bases. Keep the actual
        // call site for allocations, even inside the same recursive body.
        let read_edge = if self.instances[caller].template == self.instances[target].template {
            edges.insert(Edge {
                operation: Operation::Recursive,
                ..key
            })
        } else {
            edge
        };
        let app = self.facts.enter_application(edge, read_edge, actuals);
        for index in 0..self.facts.origins.scopes[target].replaced_by_callers.len() {
            let (id, loc) = self.facts.origins.scopes[target].replaced_by_callers[index];
            let origin = self.import_object(&app, id, None);
            self.facts.write_origin(loc, origin);
        }
        if self.instances[target].invocation.boxed() {
            for (slot, value) in self.instances[target]
                .activation
                .locations()
                .zip(actuals.args)
            {
                self.constrain_references(value.origin, self.facts[slot]);
            }
        }
        self.facts.subscriptions.read(caller, Fact::Effects(target));
        let mut rows = Cursor::All(self.facts.origins.scopes[target].residual);
        while let Some((key, slot)) = rows.entry(&self.facts.origins.slots) {
            let key = key.import_key(self.types, self.ctx, actuals);
            let (stored, delivery) = self.import_value(&app, slot);
            self.import_effect(delivery, |solver| {
                solver.apply_residual(caller, key, stored);
            });
        }
        let end = self.facts.origins.scopes[target].outputs.len();
        for index in (0..end).rev() {
            let id = self.facts.origins.scopes[target].outputs[index];
            let object = &self.facts.origins.objects[id];
            if !matches!(object.name, Origin::Invoke(_)) && self.facts.origins.has_no_transfer(id) {
                self.facts.subscriptions.read(caller, Fact::Origin(id));
                continue;
            }
            let base = self.import_object(&app, id, None);
            if base != Provenance::Pending
                && !matches!(self.facts.origins.objects[id].name, Origin::Invoke(_))
            {
                self.transfer_slots(&app, id, base);
            }
        }
        let (result, _) = self.import_value(&app, self.instances[target].return_loc);
        let (thrown, _) = self.import_value(&app, self.instances[target].throw_loc);
        self.facts.origins.substitutions.leave(app);
        let view = self.index.view(self.instances[target].template);
        if view.is_async {
            let site = Site::new(target, Operation::Builtin(Home::PromisePrototype, None))
                .allocate_at(edge, site);
            let promise = self.facts.allocation(site);
            let ty = self.awaited_type(caller, result.ty);
            self.constrain_record(caller, result.origin, ty);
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
                            Value::new(plan.value(), origin),
                        );
                    }
                    Settler::Reject(_) => self.store(caller, dest, Selector::Rejected, value),
                }
            }
            self.constrain_record(caller, result.origin, result.ty);
            result.origin
        }
    }
}
