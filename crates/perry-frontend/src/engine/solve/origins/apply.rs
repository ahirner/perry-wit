//! Instantiate the reachable part of an instance's graph at an executing call.
//! Code lookup, including looking up a witness, never imports a store.
use super::*;

mod site;

#[derive(Clone, Copy)]
struct Actuals<'a> {
    site: Site,
    receiver: Provenance,
    function: Provenance,
    reject: Option<Provenance>,
    args: &'a [Value],
    spread: Option<usize>,
}

impl<'a> Actuals<'a> {
    fn inputs(self) -> impl Iterator<Item = Provenance> + 'a {
        [self.receiver, self.function]
            .into_iter()
            .chain(self.args.iter().map(|arg| arg.origin))
    }
}

struct Application<'a> {
    edge: EdgeId,
    read_edge: EdgeId,
    actuals: Actuals<'a>,
    mapped: FxHashMap<Members, Option<Provenance>>,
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

    pub(in crate::engine::solve) fn apply_generated(
        &mut self,
        caller: InstanceId,
        expr: Option<ExprIdx>,
        function: Runtime,
        target: InstanceId,
        args: &[Value],
    ) -> Provenance {
        let site = Site::new(caller, Operation::Generated(expr, function));
        self.apply_instance(
            Actuals {
                site,
                receiver: Provenance::EMPTY,
                function: Provenance::EMPTY,
                args,
                spread: None,
                reject: None,
            },
            0,
            target,
        )
    }

    pub(super) fn subscribed_value(&mut self, reader: InstanceId, loc: LocId) -> (Value, Delivery) {
        let delivery = self.facts.subscriptions.read(reader, Fact::Storage(loc));
        (self.facts.values[loc], delivery)
    }

    fn import_property(&mut self, actuals: Actuals<'_>, key: Property) -> Property {
        let Property::Argument(i) = key else {
            return key;
        };
        let i = i as usize;
        let Some(value) = actuals
            .args
            .get(i)
            .filter(|_| actuals.spread.is_none_or(|start| i < start))
        else {
            return Property::Any;
        };
        match (self.types.kind(value.ty), value.origin) {
            (TyKind::Literal(name), _) => {
                Property::Field(self.types.intern_name(name.get(self.ctx)))
            }
            (_, Provenance::Parameter(index)) => Property::Argument(index),
            _ => Property::Any,
        }
    }

    fn import_key(&mut self, actuals: Actuals<'_>, key: Selector) -> Selector {
        match key {
            Member(part, k) => Member(part, self.import_property(actuals, k)),
            Selector::Own(part, k) => Selector::Own(part, self.import_property(actuals, k)),
            Selector::Enumerated(part, k) => {
                Selector::Enumerated(part, self.import_property(actuals, k))
            }
            Selector::Absent(k) => Selector::Absent(self.import_property(actuals, k)),
            _ => key,
        }
    }

    fn import_value(&mut self, app: &mut Application<'_>, loc: LocId) -> (Value, Delivery) {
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

    fn import_origin(&mut self, app: &mut Application<'_>, origin: Provenance) -> Provenance {
        let members = origin.members();
        let mapped = match members {
            Members::Empty => return origin,
            Members::One(id) => self.import_object(app, id),
            Members::Set(_) => {
                if let Some(&Some(value)) = app.mapped.get(&members) {
                    value
                } else {
                    let mut mapped = Vec::new();
                    self.for_origins(origin, |solver, id| {
                        mapped.push(solver.import_object(app, id))
                    });
                    let value = self.facts.origins.union(&mapped);
                    app.mapped.insert(members, Some(value));
                    value
                }
            }
        };
        if origin.is_open() {
            self.facts.origins.join(mapped, Provenance::UNKNOWN)
        } else {
            mapped
        }
    }

    fn import_object(&mut self, app: &mut Application<'_>, id: OriginId) -> Provenance {
        #[cfg(test)]
        {
            self.facts.origins.work.imports += 1;
        }
        let actuals = app.actuals;
        let reader = actuals.site.owner;
        if let Some(&mapped) = app.mapped.get(&Members::One(id)) {
            if let Some(origin) = mapped {
                return origin;
            }
            // Only a back edge needs a persistent approximation. All other
            // substitutions read their dependencies directly.
            let key = (app.read_edge, id);
            let image = match self.facts.origins.images.get(&key) {
                Some(&loc) => loc,
                None => {
                    let loc = self.facts.alloc(Ty::BOTTOM);
                    self.facts.origins.images.insert(key, loc);
                    loc
                }
            };
            return self.subscribed_value(reader, image).0.origin;
        }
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
                app.mapped.insert(Members::One(id), Some(base));
                self.transfer_slots(app, id, base);
                return base;
            }
            Origin::Invoke(call) => {
                app.mapped.insert(Members::One(id), None);
                self.apply_callback(call, Some(app))
            }
            Origin::Load(site, key, bases) => {
                app.mapped.insert(Members::One(id), None);
                self.facts.subscriptions.read(reader, Fact::Origin(id));
                let bases = self.import_origin(app, bases);
                let site = Site {
                    owner: reader,
                    ..site.import(app.read_edge)
                };
                let key = self.import_key(actuals, key);
                self.load(site, bases, key)
            }
        };
        let origin = if let Some(&image) = self.facts.origins.images.get(&(app.read_edge, id)) {
            self.facts.write_origin(image, origin);
            self.facts.values[image].origin
        } else {
            origin
        };
        app.mapped.insert(Members::One(id), Some(origin));
        origin
    }

    fn transfer_slots(&mut self, app: &mut Application<'_>, id: OriginId, base: Provenance) {
        let caller = app.actuals.site.owner;
        self.facts.subscriptions.read(caller, Fact::Origin(id));
        if self.facts.origins.objects[id].visibility.exposed() {
            self.expose(base);
        }
        let mut rows = self.facts.origins.objects[id].slots;
        while let Some((key, slot)) = self.facts.origins.next_entry(&mut rows) {
            let key = self.import_key(app.actuals, key);
            match key {
                Selector::Lookup(probe) => {
                    if self.has_property(caller, base, probe) {
                        self.facts.write(self.types, slot, Ty::BOOLEAN);
                    }
                    continue;
                }
                Selector::Inspect(inventory) => {
                    let keys = self.inspect_properties(caller, base, inventory);
                    let candidates = self.facts.origins.candidates.entry(slot).or_default();
                    let before = candidates.len();
                    candidates.extend(self.observations.properties[keys].iter().map(
                        |&(part, key)| match key {
                            Property::Argument(_) => (part, Property::Any),
                            _ => (part, key),
                        },
                    ));
                    if candidates.len() != before {
                        self.facts.mark(Fact::Storage(slot));
                    }
                    continue;
                }
                _ => {}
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
                0,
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

    pub(super) fn implicit_next(&mut self, site: Site, source: Provenance) -> Provenance {
        use Runtime::*;
        if !self.has_property(site.owner, source, Probe::Iterator) {
            return Provenance::EMPTY;
        }
        let owner = site.owner;
        let index = self.generated_site(owner);
        let mut call = |function: Runtime, args: &[Value]| {
            let Some(call) = function.generated(&self.generated_calls[owner], index) else {
                return Provenance::EMPTY;
            };
            self.apply_generated(owner, index, function, call, args)
        };
        let state = Value::dynamic(call(
            OpenIterator,
            &[Value::dynamic(source), Value::scalar(Ty::BOOLEAN)],
        ));
        call(StepIterator, &[state, Value::scalar(Ty::NUMBER)]);
        let item = call(IteratorValue, &[state]);
        call(CloseIterator, &[state, Value::scalar(Ty::BOOLEAN)]);
        item
    }

    fn apply_instance(
        &mut self,
        actuals: Actuals<'_>,
        role: impl Into<Role>,
        target: InstanceId,
    ) -> Provenance {
        let site = actuals.site;
        let caller = site.owner;
        if let TemplateKind::Builtin(builtin) =
            self.index.view(self.instances[target].template).kind
            && let crate::engine::boundary::BoxedBuiltin::Resume(kind, mode) = builtin.action
        {
            let input = actuals.args.first();
            let result = self.resume_step(actuals, actuals.receiver, input, kind);
            if kind == builtins::GeneratorKind::Sync
                && mode == 1
                && let Some(&value) = input
            {
                let completed = self.iteration_result(site, value);
                return self.facts.origins.join(result, completed);
            }
            return result;
        }
        let edges = &mut self.facts.origins.edges;
        let role = role.into();
        let key = Edge {
            caller,
            operation: site.operation,
            role,
        };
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
        let mut app = Application {
            edge,
            read_edge,
            actuals,
            mapped: FxHashMap::default(),
        };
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
        let mut rows = self.facts.origins.scopes[target].residual;
        while let Some((key, slot)) = self.facts.origins.next_entry(&mut rows) {
            let key = self.import_key(actuals, key);
            let (stored, delivery) = self.import_value(&mut app, slot);
            self.import_effect(delivery, |solver| {
                solver.mutate(caller, Value::dynamic(Provenance::UNKNOWN), key, stored);
            });
        }
        let mut output = self.facts.origins.scopes[target].outputs;
        while let Some(id) = output {
            output = self.facts.origins.objects[id].visibility.next();
            let base = self.import_object(&mut app, id);
            if !matches!(self.facts.origins.objects[id].name, Origin::Invoke(_)) {
                self.transfer_slots(&mut app, id, base);
            }
        }
        let (result, _) = self.import_value(&mut app, self.instances[target].return_loc);
        let (thrown, _) = self.import_value(&mut app, self.instances[target].throw_loc);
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

    pub(super) fn call_target(
        &mut self,
        reader: InstanceId,
        id: OriginId,
        probe: CallProbe,
    ) -> bool {
        let known = match self.facts.origins.objects[id].name {
            Origin::Alloc(Site {
                operation: Operation::Bound(_),
                ..
            }) => true,
            Origin::Alloc(_) | Origin::Input(_, Port::Function(_)) => self.origin_arm(id).is_some(),
            _ => {
                let proof = self
                    .facts
                    .slot(Target::Named(id), Selector::Lookup(Probe::Call(probe)));
                return self.facts.read_storage(reader, proof).1 != Ty::BOTTOM;
            }
        };
        match probe {
            CallProbe::Known => known,
            CallProbe::Opaque => !known,
        }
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
            PropertyOp::Get | PropertyOp::Own | PropertyOp::Copy { .. } => {
                (Getter, Role::Get(key), None)
            }
            PropertyOp::Set(value) => (Setter, Role::Set(key), Some(value)),
        };
        let slot = |part| match op {
            PropertyOp::Own => Selector::Own(part, key),
            PropertyOp::Copy { .. } => Selector::Enumerated(part, key),
            _ => Member(part, key),
        };
        let accessor = slot(part);
        let exists = match op {
            PropertyOp::Copy { getter } => getter,
            _ => {
                let keys = self.inspect_properties(site.owner, base, Inventory::Accessors);
                self.observations.properties[keys]
                    .iter()
                    .any(|&(part, key)| accessor.overlaps(Member(part, key), self.types))
            }
        };
        let result = if exists {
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

    // A concrete function runs in this body. A symbolic one waits for the
    // caller that supplies it, along with its receiver and argument origins.
    fn defer_call(&mut self, actuals: Actuals<'_>, role: Role) -> Provenance {
        let mut later = Vec::new();
        let mut known = Vec::new();
        let reader = actuals.site.owner;
        let explicit = !matches!(role, Role::Get(_) | Role::Set(_));
        self.for_origins(actuals.function, |solver, id| {
            if solver.call_target(reader, id, CallProbe::Known) {
                let value = Provenance::one(id);
                match solver.facts.origins.objects[id].name {
                    Origin::Input(_, Port::Function(_)) | Origin::Alloc(_) => known.push(value),
                    _ => later.push(value),
                }
            }
        });
        let fallback = if explicit
            && self.has_property(reader, actuals.function, Probe::Call(CallProbe::Opaque))
        {
            for origin in actuals.inputs() {
                self.expose(origin);
            }
            let unknown = Value::dynamic(Provenance::UNKNOWN);
            self.note_element_write(unknown.ty);
            self.mutate(reader, unknown, Member(Data, Property::Any), unknown);
            unknown.origin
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
        self.facts.cache.clear();
        self.facts.subscriptions.active_site = None;
        Ok(())
    }

    fn apply_callback(
        &mut self,
        call: InvocationId,
        mut caller: Option<&mut Application<'_>>,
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
        let mut read = |loc| match &mut caller {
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
        if let Some(app) = &caller {
            site = Site {
                owner: app.actuals.site.owner,
                ..site.import(app.read_edge)
            };
            role = match role {
                Role::Get(k) => Role::Get(self.import_property(app.actuals, k)),
                Role::Set(k) => Role::Set(self.import_property(app.actuals, k)),
                _ => role,
            };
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
        self.guards.execution = if delivery == Delivery::Immediate {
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
                self.apply_instance(actuals, role, id)
            }
            Some(FunctionTarget::Dispatcher(id)) => {
                let mut origin = Provenance::Pending;
                self.for_each_arm(id, |solver, target| {
                    let arm = solver.apply_instance(actuals, role, target);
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
