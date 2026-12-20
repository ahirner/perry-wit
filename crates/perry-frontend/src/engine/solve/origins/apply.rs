//! Instantiate the reachable part of an instance's graph at an executing call.
//! Code lookup, including looking up a witness, never imports a store.
use super::*;
use crate::engine::types::{Scoped, SetImageId};

mod site;

type Actuals<'a> = sites::Actuals<'a, Home>;

impl<'a> Actuals<'a> {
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

struct Application<'a> {
    edge: EdgeId,
    read_edge: EdgeId,
    actuals: Actuals<'a>,
    objects: SubstitutionId,
    sets: SetImageId,
}

enum Image {
    Visiting(Vec<SetImageId>),
    Known(Provenance),
}

enum Progress {
    Reading {
        rest: walk::Walk,
        current: Option<OriginId>,
    },
    Ready(Provenance),
}

struct SetImage {
    progress: Progress,
    pending: Vec<Provenance>,
}

#[derive(Default)]
pub(super) struct Substitutions {
    objects: Scoped<OriginId, SubstitutionId, Image>,
    sets: Scoped<OriginSetId, SetImageId, SetImage>,
}

impl Substitutions {
    fn enter<'a>(&self, edge: EdgeId, read_edge: EdgeId, actuals: Actuals<'a>) -> Application<'a> {
        Application {
            edge,
            read_edge,
            actuals,
            objects: self.objects.start(),
            sets: self.sets.start(),
        }
    }

    fn leave(&mut self, app: Application<'_>) {
        self.objects.leave(app.objects);
        self.sets.leave(app.sets);
    }
}

impl Solver<'_, '_> {
    pub(in crate::engine::solve) fn request_call(
        &mut self,
        req: InstanceReq<'_>,
    ) -> Result<(InstanceId, Ty)> {
        let (caller, args, receiver) = (req.caller, req.args, req.receiver);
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
                (Port::Parameter(i), _) if callee.invocation != Invocation::VariableArity => {
                    args.get(i as usize).copied()
                }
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

    pub(super) fn subscribed_value(&mut self, reader: InstanceId, loc: LocId) -> (Value, Delivery) {
        let delivery = self.facts.subscriptions.read(reader, Fact::Storage(loc));
        (self.facts.values[loc], delivery)
    }

    fn import_value(&mut self, app: &Application<'_>, loc: LocId) -> (Value, Delivery) {
        let (value, delivery) = self.subscribed_value(app.actuals.site.owner, loc);
        let origin = match value.origin {
            Provenance::Parameter(i) => {
                if app.actuals.spread.is_none()
                    && let Some(actual) = app.actuals.args.get(i as usize)
                    && !self.types.may_reference(actual.ty)
                {
                    return (*actual, delivery);
                }
                Provenance::EMPTY
            }
            Provenance::Field(base, name) => {
                Provenance::field(self.import_origin(app, Provenance::Known(base)), name)
            }
            origin => self.import_origin(app, origin),
        };
        (Value { origin, ..value }, delivery)
    }

    fn import_origin(&mut self, app: &Application<'_>, origin: Provenance) -> Provenance {
        let mapped = match origin.members() {
            Members::Empty => return origin,
            Members::One(id) => self.import_object(app, id, None),
            Members::Set(set) => self.import_set(app, set),
        };
        if origin.is_open() {
            self.facts.origins.join(mapped, Provenance::UNKNOWN)
        } else {
            mapped
        }
    }

    /// Reentry can finish this walk while a member is being imported.
    /// Once complete, only changed back edges can add new contributions.
    fn import_set(&mut self, app: &Application<'_>, set: OriginSetId) -> Provenance {
        let sets = &mut self.facts.origins.substitutions.sets;
        let row = sets.find(set, app.sets).unwrap_or_else(|| {
            let progress = Progress::Reading {
                rest: Members::Set(set).walk(),
                current: None,
            };
            sets.insert(
                set,
                SetImage {
                    progress,
                    pending: Vec::new(),
                },
            )
        });
        loop {
            let origins = &mut self.facts.origins;
            let mapped = origins.substitutions.sets.at(row);
            match &mut mapped.progress {
                Progress::Ready(value) if mapped.pending.is_empty() => return *value,
                Progress::Ready(value) => {
                    mapped.pending.push(*value);
                }
                Progress::Reading { rest, current } => {
                    let id = current.or_else(|| rest.next(&origins.sets));
                    if let Some(id) = id {
                        *current = Some(id);
                        let next = self.import_object(app, id, Some(row));
                        let mapped = self.facts.origins.substitutions.sets.at(row);
                        if let Progress::Reading { current, .. } = &mut mapped.progress {
                            *current = None;
                            mapped.pending.push(next);
                        }
                        continue;
                    }
                }
            }
            let terms = std::mem::take(&mut mapped.pending);
            let value = origins.union(&terms);
            origins.substitutions.sets.at(row).progress = Progress::Ready(value);
            return value;
        }
    }

    #[inline]
    fn import_object(
        &mut self,
        app: &Application<'_>,
        id: OriginId,
        subscriber: Option<SetImageId>,
    ) -> Provenance {
        #[cfg(test)]
        {
            self.facts.origins.work.imports += 1;
        }
        let objects = &mut self.facts.origins.substitutions.objects;
        let Some(row) = objects.find(id, app.objects) else {
            return self.instantiate_object(app, id);
        };
        match objects.at(row) {
            Image::Known(origin) => return *origin,
            Image::Visiting(readers) => readers.extend(subscriber),
        }
        // Only a back edge needs a persistent approximation.
        let key = (app.read_edge, id);
        let image = match self.facts.origins.images.get(&key) {
            Some(&loc) => loc,
            None => {
                let loc = self.facts.alloc(Ty::BOTTOM);
                self.facts.origins.images.insert(key, loc);
                loc
            }
        };
        self.subscribed_value(app.actuals.site.owner, image)
            .0
            .origin
    }

    fn instantiate_object(&mut self, app: &Application<'_>, id: OriginId) -> Provenance {
        let actuals = app.actuals;
        let reader = actuals.site.owner;
        let objects = &mut self.facts.origins.substitutions.objects;
        let row = objects.insert(id, Image::Visiting(Vec::new()));
        let origin = match self.facts.origins.objects[id].name {
            Origin::Input(instance, port) => match port {
                Port::Pack(pack) => {
                    let i = match pack {
                        ArgumentPack::All => 0,
                        ArgumentPack::Rest { first, .. } => first,
                    };
                    let site = Site::new(instance, Operation::Pack(pack))
                        .allocate_at(app.edge, actuals.site);
                    let base = self.facts.allocation(site);
                    let start = actuals.spread.map_or(i as usize, |s| s.min(i as usize));
                    for &arg in actuals.args.iter().skip(start) {
                        self.store(reader, base, Member(Data, Property::Element), arg);
                    }
                    base
                }
                Port::Parameter(i) => match actuals.spread {
                    Some(start) if start <= i as usize => actuals
                        .args
                        .iter()
                        .skip(start)
                        .fold(Provenance::EMPTY, |r, v| {
                            self.facts.origins.join(r, v.origin)
                        }),
                    _ => match actuals.args.get(i as usize) {
                        Some(value) => value.origin,
                        None if matches!(actuals.site.operation, Operation::Generated(..)) => {
                            Provenance::UNKNOWN
                        }
                        None => Provenance::EMPTY,
                    },
                },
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
                Port::Global | Port::Class(..) | Port::Function(_) => {
                    self.facts.input(reader, port)
                }
                Port::Binding(local) => {
                    if self.index.locals.rows[local].owner == TemplateId::INIT
                        || matches!(actuals.function, Provenance::Pending | Provenance::EMPTY)
                    {
                        self.binding_origin(reader, local)
                    } else {
                        self.load(actuals.site, actuals.function, Selector::Binding(local))
                    }
                }
            },
            Origin::Alloc(site) => {
                let base = self
                    .facts
                    .allocation(site.allocate_at(app.edge, actuals.site));
                *self.facts.origins.substitutions.objects.at(row) = Image::Known(base);
                self.transfer_slots(app, id, base);
                return base;
            }
            Origin::Invoke(call) => self.apply_callback(call, Some(app)),
            Origin::Load(site, key, bases) => {
                self.facts.subscriptions.read(reader, Fact::Origin(id));
                let bases = self.import_origin(app, Provenance::Known(bases));
                let site = Site {
                    owner: reader,
                    ..site.import(app.read_edge)
                };
                let key = key.import_key(self.types, self.ctx, actuals.args, actuals.spread);
                self.load(site, bases, key)
            }
        };
        let slot = self.facts.origins.images.get(&(app.read_edge, id)).copied();
        let (origin, changed) = if let Some(slot) = slot {
            let changed = self.facts.write_origin(slot, origin);
            (self.facts.values[slot].origin, changed)
        } else {
            (origin, false)
        };
        let bindings = &mut self.facts.origins.substitutions;
        let previous = std::mem::replace(bindings.objects.at(row), Image::Known(origin));
        if changed && let Image::Visiting(readers) = previous {
            for set in readers {
                bindings.sets.at(set).pending.push(origin);
            }
        }
        origin
    }

    fn transfer_slots(&mut self, app: &Application<'_>, id: OriginId, base: Provenance) {
        let caller = app.actuals.site.owner;
        let timing = self.facts.subscriptions.read(caller, Fact::Origin(id));
        if self.facts.origins.objects[id].visibility.exposed() {
            self.expose(base);
        }
        if self.facts.origins.objects[id].accepts_caller_properties(timing) {
            self.connect_demands(app.edge, id, base);
        }
        for probe in [CallProbe::Known, CallProbe::Opaque] {
            if self.facts.origins.objects[id].calls[probe as usize] == Interest::Waiting
                && self.can_call(caller, base, probe)
            {
                self.facts.call_interest(id, probe, Interest::Ready);
            }
        }
        let mut rows = Cursor::all(self.facts.origins.objects[id].slots);
        while let Some((key, slot)) = rows.entry(&self.facts.origins.slots) {
            let key = key.import_key(self.types, self.ctx, app.actuals.args, app.actuals.spread);
            if let Selector::Lookup(probe) = key {
                if let Some(found) = self.presence(caller, base, probe) {
                    self.facts.write(self.types, slot, found.evidence());
                }
                continue;
            }
            let (value, delivery) = self.import_value(app, slot);
            if matches!(self.facts.origins.objects[id].name, Origin::Alloc(_))
                && let Provenance::Known(Members::One(object)) = base
            {
                self.store(caller, base, key, value);
                match key {
                    // Only demand travels back. Keep the argument in the caller until substitution.
                    Selector::Sent => {
                        let sent = self.facts.slot(Target::Named(object), key);
                        if self.facts.read_storage(caller, sent).1 != Ty::BOTTOM {
                            self.facts.write(self.types, slot, Ty::VOID);
                        }
                    }
                    Member(Data, Property::Field(_))
                    | Selector::CollectionKey
                    | Selector::CollectionValue
                        if !matches!(
                            self.allocation_site(id),
                            Some(SiteResolution::ClassNew(_))
                        ) =>
                    {
                        let needed = self.field_layout(caller, object, key, value.ty);
                        if needed != value.ty {
                            self.write_loc(slot, needed);
                        }
                    }
                    _ => {}
                }
                continue;
            }
            self.import_effect(delivery, |solver| {
                solver.mutate(caller, Value::dynamic(base), key, value);
            });
            if let Selector::Capture(local) = key
                && let Some(view) = self.read_local_value(caller, local)
                && view != value.ty
            {
                self.constrain_record(caller, value.origin, view);
            }
        }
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
                    site,
                    receiver: Provenance::EMPTY,
                    function: Provenance::EMPTY,
                    reject: Some(dest),
                    args: &[Value::dynamic(source)],
                    spread: None,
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
                if facts.call_interest(id, probe, Interest::Waiting) == Interest::Ready {
                    return Some(Callee::Supplied);
                }
                if !matches!(facts.origins.objects[id].name, Origin::Invoke(_)) {
                    facts.publish(id);
                }
                facts.subscriptions.read(reader, Fact::Origin(id));
                return None;
            }
        };
        (local == (probe == CallProbe::Known)).then_some(Callee::Local)
    }

    fn apply_boxed(&mut self, actuals: Actuals<'_>, role: usize, construct: bool) -> Provenance {
        let call = self.defer_call(
            actuals,
            if construct {
                Role::Construct(role)
            } else {
                Role::Call(role)
            },
        );
        let result = self.resume_value(actuals.site, call, actuals.reject);
        if construct {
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
        let accessor = slot(part);
        let parts = match op {
            PropertyOp::Copy(parts) => parts,
            _ => self
                .inspect_properties(site.owner, base, Inventory::Accessors)
                .parts(key),
        };
        let result = if parts.has(part) {
            let function = self.load(site, base, accessor);
            let call = self.defer_call(
                Actuals {
                    site,
                    receiver: receiver.origin,
                    function,
                    args: value.as_slice(),
                    spread: None,
                    reject: None,
                },
                role,
            );
            self.resume_value(site, call, None)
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

    fn opaque_invocation(
        &mut self,
        reader: InstanceId,
        inputs: impl IntoIterator<Item = Provenance>,
    ) -> Provenance {
        for origin in inputs {
            self.expose(origin);
        }
        let unknown = Value::dynamic(Provenance::UNKNOWN);
        self.note_element_write(unknown.ty);
        self.mutate(reader, unknown, Member(Data, Property::Any), unknown);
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
        let inputs = self.facts.origins.calls[call];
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
        let inputs = self.facts.origins.calls[call];
        let InvocationKey {
            mut site,
            mut role,
            spread,
            ..
        } = inputs.key;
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
                *key =
                    key.import_property(self.types, self.ctx, app.actuals.args, app.actuals.spread);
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
        let construct = matches!(role, Role::Construct(_) | Role::BoundConstruct);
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
            let call = self.defer_call(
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
            );
            results.push(self.resume_value(site, call, actuals.reject));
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

    fn apply_target(
        &mut self,
        actuals: Actuals<'_>,
        role: usize,
        target: CallTarget,
    ) -> Provenance {
        match target.callee() {
            Some(FunctionTarget::Direct(id) | FunctionTarget::Closure(id)) => {
                self.apply_instance(actuals, Role::Call(role), id)
            }
            Some(FunctionTarget::Dispatcher(id)) => {
                let mut origin = Provenance::Pending;
                self.for_each_arm(id, |solver, target| {
                    let arm = solver.apply_instance(actuals, Role::Call(role), target);
                    origin = solver.facts.origins.join(origin, arm);
                });
                origin
            }
            Some(FunctionTarget::Boxed) => {
                // A boxed dispatcher can still reach a specific guest closure.
                // Keep its writes and fresh allocations alongside the open arm.
                self.apply_boxed(actuals, role, target == CallTarget::Construct)
            }
            None => Provenance::EMPTY,
        }
    }
}

impl Evaluate for Solver<'_, '_> {
    type Home = Home;

    fn probe(&mut self, owner: InstanceId, source: Provenance, probe: Probe) -> Option<CallProbe> {
        self.presence(owner, source, probe)
    }

    fn reenter(&mut self, owner: InstanceId, source: Provenance) {
        self.opaque_invocation(owner, [source]);
    }

    fn apply_instance(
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
        let app = self
            .facts
            .origins
            .substitutions
            .enter(edge, read_edge, actuals);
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
        let mut rows = Cursor::all(self.facts.origins.scopes[target].residual);
        while let Some((key, slot)) = rows.entry(&self.facts.origins.slots) {
            let key = key.import_key(self.types, self.ctx, actuals.args, actuals.spread);
            let (stored, delivery) = self.import_value(&app, slot);
            self.import_effect(delivery, |solver| {
                solver.mutate(caller, Value::dynamic(Provenance::UNKNOWN), key, stored);
            });
        }
        let end = self.facts.origins.scopes[target].outputs.len();
        for index in (0..end).rev() {
            let id = self.facts.origins.scopes[target].outputs[index];
            let base = self.import_object(&app, id, None);
            if !matches!(self.facts.origins.objects[id].name, Origin::Invoke(_)) {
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
                            Value {
                                ty: plan.value(),
                                origin,
                            },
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

#[test]
fn recursive_set_includes_each_back_edge_once() {
    for n in [2, 4, 8, 16] {
        super::tests::inspect("", |s, owner| {
            let site = Site::new(owner, Operation::Recursive);
            s.facts.subscriptions.active_site = Some((owner, None));
            let edge = super::tests::call_edge(s, owner, 0);
            let mut sites = IdxVec::<ExprIdx, _>::new();
            let mut expected = Vec::new();
            let mut bases = Vec::new();
            let mut loads = Vec::new();
            for _ in 0..n {
                let at = Site::new(owner, Operation::Pair(sites.push(())));
                let base = s.facts.allocation(at);
                bases.push(base);
                loads.push(Provenance::one(s.facts.intern(Origin::Load(
                    at,
                    Selector::CollectionKey,
                    base.members(),
                ))));
                expected.push(s.facts.allocation(at.allocate_at(edge, site)));
            }
            let sources = s.facts.origins.union(&loads);
            for base in bases {
                for (key, value) in [
                    (Selector::CollectionKey, base),
                    (Selector::CollectionValue, sources),
                ] {
                    s.store(owner, base, key, Value::dynamic(value));
                }
            }
            let actuals = Actuals {
                site,
                receiver: Provenance::EMPTY,
                function: Provenance::EMPTY,
                args: &[],
                spread: None,
                reject: None,
            };
            let app = s.facts.origins.substitutions.enter(edge, edge, actuals);
            let before = s.facts.origins.work.imports;
            let observed = s.import_origin(&app, sources);
            let count = s.facts.origins.work.imports;
            let reread = s.import_origin(&app, sources);
            let target = s.facts.origins.union(&expected);
            assert_eq!((observed, reread), (target, target));
            assert_eq!(
                s.facts.origins.work.imports, count,
                "replayed stable members"
            );
            // Each load imports its base, that base's key and a pending back edge.
            assert!(count - before <= 4 * n, "restarted a suspended set");
            s.facts.origins.substitutions.leave(app);
        });
    }
}
