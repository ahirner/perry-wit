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

    pub(super) fn subscribed_value(&mut self, reader: InstanceId, loc: LocId) -> Value {
        self.subscriptions.read(reader, Fact::Storage(loc));
        self.facts.values[loc]
    }

    fn import_property(&mut self, actuals: Actuals<'_>, key: Property) -> Property {
        let Property::Argument(i) = key else {
            return key;
        };
        match actuals
            .args
            .get(i as usize)
            .filter(|_| actuals.spread.is_none_or(|start| start > i as usize))
        {
            Some(v) if let TyKind::Literal(name) = self.types.kind(v.ty) => {
                Property::Field(self.types.intern_name(name.get(self.ctx)))
            }
            Some(v) if let Provenance::Parameter(i) = v.origin => Property::Argument(i),
            Some(v) if let Provenance::Names(id) = v.origin => Property::Names(id),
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

    fn import_value(&mut self, app: &mut Application<'_>, loc: LocId) -> Value {
        let value = self.subscribed_value(app.actuals.site.owner, loc);
        let origin = match value.origin {
            Provenance::Parameter(i) => {
                if app.actuals.spread.is_none()
                    && let Some(actual) = app.actuals.args.get(i as usize)
                    && !self.types.may_reference(actual.ty)
                {
                    return *actual;
                }
                Provenance::EMPTY
            }
            Provenance::Field(base, name) => {
                Provenance::field(self.import_origin(app, Provenance::Known(base)), name)
            }
            origin => self.import_origin(app, origin),
        };
        Value { origin, ..value }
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
            self.facts.origins.import_requests += 1;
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
            return self.subscribed_value(reader, image).origin;
        }
        let origin = match self.facts.origins.objects[id].name {
            Origin::Input(instance, port) => match port {
                Port::Pack(pack) => {
                    let i = match pack {
                        ArgumentPack::All => 0,
                        ArgumentPack::Rest(i) => i,
                    };
                    let site = Site::new(instance, Operation::Pack(pack)).import(app.edge);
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
                Port::Environment(template) => {
                    if template == TemplateId::INIT
                        || matches!(actuals.function, Provenance::Pending | Provenance::EMPTY)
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
            },
            Origin::Alloc(site) => {
                let base = self.facts.allocation(site.import(app.edge));
                app.mapped.insert(Members::One(id), Some(base));
                self.transfer_slots(app, id, base);
                return base;
            }
            Origin::Invoke(call) => {
                app.mapped.insert(Members::One(id), None);
                let InvocationInputs {
                    key:
                        InvocationKey {
                            site, role, spread, ..
                        },
                    deferred,
                    receiver,
                    args,
                    ..
                } = self.facts.origins.calls[call];
                let site = Site {
                    owner: reader,
                    ..site.import(app.read_edge)
                };
                let function = self.import_value(app, deferred).origin;
                let receiver = self.import_value(app, receiver).origin;
                let args = args
                    .locations()
                    .map(|arg| self.import_value(app, arg))
                    .collect::<Vec<_>>();
                let actuals = Actuals {
                    site,
                    function,
                    receiver,
                    args: &args,
                    spread,
                    reject: None,
                };
                let role = match role {
                    Role::Get(k) => Role::Get(self.import_property(app.actuals, k)),
                    Role::Set(k) => Role::Set(self.import_property(app.actuals, k)),
                    _ => role,
                };
                self.defer_call(actuals, role)
            }
            Origin::Load(site, key, bases) => {
                app.mapped.insert(Members::One(id), None);
                self.subscriptions.read(reader, Fact::Origin(id));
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

    fn invalidate_store(&mut self, site: Site, key: Selector) {
        use super::super::writes::Write;
        if let Operation::Expression(expr)
        | Operation::Descriptor(expr, _)
        | Operation::Generated(Some(expr), _) = site.operation
            && !matches!(
                self.inst_sites[site.owner]
                    .get(expr)
                    .and_then(|entry| entry.resolution),
                Some(SiteResolution::TimerStart { .. })
            )
        {
            let write = match key {
                Selector::Capture(local) => Write::Local(self.index.locals.rows[local].id),
                Member(Data, Property::Any) => Write::Reentry,
                key if key.property().is_some()
                    || matches!(key, Selector::Prototype | Selector::Absent(_)) =>
                {
                    Write::Heap
                }
                _ => return,
            };
            self.record_write(site.owner, expr, write);
        }
    }

    fn transfer_slots(&mut self, app: &mut Application<'_>, id: OriginId, base: Provenance) {
        let caller = app.actuals.site.owner;
        self.subscriptions.read(caller, Fact::Origin(id));
        if self.facts.origins.objects[id].visibility.exposed() {
            self.expose(base);
        }
        let mut rows = self.facts.origins.objects[id].slots;
        while let Some(row) = rows {
            let Projection { key, slot, next } = self.facts.origins.slots[row];
            rows = next;
            let key = self.import_key(app.actuals, key);
            match key {
                Selector::Lookup(probe) => {
                    if self.has_property(caller, base, probe) {
                        self.facts.write(self.types, slot, Ty::DYNAMIC);
                    }
                    continue;
                }
                Selector::Inspect(inventory) => {
                    self.inspect_properties(caller, base, inventory, |solver, part, k| {
                        let k = if matches!(k, Property::Argument(_)) {
                            Property::Any
                        } else {
                            k
                        };
                        if solver
                            .facts
                            .origins
                            .candidates
                            .entry(slot)
                            .or_default()
                            .insert((part, k))
                        {
                            solver.facts.mark(Fact::Storage(slot));
                        }
                    });
                    continue;
                }
                _ => {}
            }
            let value = self.import_value(app, slot);
            self.store(caller, base, key, value);
            if matches!(self.facts.origins.objects[id].name, Origin::Alloc(_))
                && let Provenance::Known(Members::One(object)) = base
            {
                match key {
                    // Only demand travels back. Keep the argument in the caller until substitution.
                    Selector::Sent => {
                        let sent = self.facts.slot(Target::Named(object), key);
                        if self.read_loc(sent, caller) != Ty::BOTTOM {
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
            self.invalidate_store(app.actuals.site, key);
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
        let key = Edge {
            caller,
            operation: site.operation,
            role: role.into(),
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
        self.subscriptions.read(caller, Fact::Effects(target));
        let scope = self.facts.origins.scopes[target];
        if scope.escapes_inputs {
            for origin in actuals.inputs() {
                self.expose(origin);
            }
            self.escape_inputs(caller);
        }
        let mut rows = scope.residual;
        while let Some(row) = rows {
            let Projection { key, slot, next } = self.facts.origins.slots[row];
            rows = next;
            let key = self.import_key(actuals, key);
            let stored = self.import_value(&mut app, slot);
            self.store(caller, Provenance::UNKNOWN, key, stored);
            self.invalidate_store(site, key);
        }
        let mut output = scope.outputs;
        while let Some(id) = output {
            output = self.facts.origins.objects[id].visibility.next();
            let base = self.import_object(&mut app, id);
            if !matches!(self.facts.origins.objects[id].name, Origin::Invoke(_)) {
                self.transfer_slots(&mut app, id, base);
            }
        }
        let result = self.import_value(&mut app, self.instances[target].return_loc);
        let thrown = self.import_value(&mut app, self.instances[target].throw_loc);
        let view = self.index.view(self.instances[target].template);
        if view.is_async {
            let site =
                Site::new(target, Operation::Builtin(Home::PromisePrototype, None)).import(edge);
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
                    self.load(
                        site,
                        actuals.function,
                        Selector::Environment(self.instances[target].template),
                    )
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

    // Arbitrary code can retain call inputs and their environments. No
    // reference to a private allocation is implied by sharing a call frame.
    fn escape_inputs(&mut self, owner: InstanceId) {
        if !std::mem::replace(&mut self.facts.origins.scopes[owner].escapes_inputs, true) {
            self.facts.mark(Fact::Effects(owner));
            let module = self.environment(owner, TemplateId::INIT);
            self.expose(module);
        }
    }

    fn opaque_call(&mut self, actuals: Actuals<'_>) {
        let owner = actuals.site.owner;
        self.invalidate_store(actuals.site, Member(Data, Property::Any));
        for origin in actuals.inputs() {
            self.expose(origin);
        }
        self.note_element_write(Ty::DYNAMIC);
        if actuals.function.is_open() && actuals.receiver.is_open() {
            self.escape_inputs(owner);
        }
        let payload = Value::dynamic(Provenance::UNKNOWN);
        self.store(
            owner,
            Provenance::UNKNOWN,
            Member(Data, Property::Any),
            payload,
        );
        self.propagate_rejection(owner, actuals.reject, payload);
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

    pub(super) fn callable(&mut self, reader: InstanceId, id: OriginId) -> bool {
        match self.facts.origins.objects[id].name {
            Origin::Alloc(Site {
                operation: Operation::Bound(_),
                ..
            }) => true,
            Origin::Alloc(_) | Origin::Input(_, Port::Function(_)) => self.origin_arm(id).is_some(),
            _ => {
                let proof = self
                    .facts
                    .slot(Target::Named(id), Selector::Lookup(Probe::Callable));
                self.read_loc(proof, reader) != Ty::BOTTOM
            }
        }
    }

    fn apply_boxed(&mut self, actuals: Actuals<'_>, role: usize, construct: bool) -> Provenance {
        self.opaque_call(actuals);
        // Exposure covers aliases of an opaque result. Only a known arm can
        // supply a particular function as the result of this invocation.
        let mut results = vec![Provenance::UNKNOWN];
        if construct {
            results.push(actuals.receiver);
        }
        let call = self.defer_call(
            actuals,
            if construct {
                Role::Construct(role)
            } else {
                Role::Call(role)
            },
        );
        results.push(self.resume_value(actuals.site, call, actuals.reject));
        self.facts.origins.union(&results)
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
            PropertyOp::Get | PropertyOp::Copy { .. } => (Getter, Role::Get(key), None),
            PropertyOp::Set(value) => (Setter, Role::Set(key), Some(value)),
        };
        let slot = |part| match op {
            PropertyOp::Copy { .. } => Selector::Enumerated(part, key),
            _ => Member(part, key),
        };
        let accessor = slot(part);
        let exists = match op {
            PropertyOp::Copy { getter } => getter,
            _ => {
                let mut exists = false;
                self.inspect_properties(
                    site.owner,
                    base,
                    Inventory::Accessors,
                    |solver, part, key| {
                        exists |= accessor.overlaps(Member(part, key), solver.types)
                    },
                );
                exists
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
            self.store_member(site.owner, receiver, Member(Data, key), value);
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
        self.for_origins(actuals.function, |solver, id| {
            if !solver.callable(actuals.site.owner, id) {
                return;
            }
            match solver.facts.origins.objects[id].name {
                Origin::Input(_, Port::Function(_)) | Origin::Alloc(_) => {
                    known.push(Provenance::one(id))
                }
                _ => later.push(Provenance::one(id)),
            }
        });
        if known.is_empty() && later.is_empty() {
            return Provenance::Pending;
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
            // A callback supplied by the caller can add keys or replace values
            // on its inputs. Keep the read with the body that supplies the call
            // or the allocation. Replaying a call does not expose a new object.
            for origin in actuals.inputs() {
                self.for_origins(origin, |solver, b| {
                    let object = &mut solver.facts.origins.objects[b];
                    if let Origin::Alloc(site) = object.name
                        && (actuals.site.context.is_none() || site.context.is_none())
                        && !object.callback_input
                    {
                        object.callback_input = true;
                        solver.facts.mark(Fact::Origin(b));
                    }
                });
            }
            let deferred = self.facts.origins.union(&later);
            self.facts.publish(id);
            self.facts.write_origin(inputs.deferred, deferred);
        }
        if !known.is_empty() {
            let known = self.facts.origins.union(&known);
            self.facts.write_origin(inputs.known, known);
            self.facts.origins.invoked.insert(call);
        }
        self.facts.write_origin(inputs.receiver, actuals.receiver);
        for (loc, &value) in inputs.args.locations().zip(actuals.args) {
            self.facts.write_slot(self.types, loc, value);
        }
        Provenance::one(id)
    }

    // Evaluate each reached invocation once per visit. A late input change
    // invalidates its reader through the same subscriptions as any other slot.
    pub(in crate::engine::solve) fn invoke_pending(&mut self) {
        for idx in 0.. {
            let Some(&call) = self.facts.origins.invoked.get_index(idx) else {
                break;
            };
            let InvocationInputs {
                key: InvocationKey {
                    site, role, spread, ..
                },
                known,
                receiver,
                args,
                outcome: dest,
                ..
            } = self.facts.origins.calls[call];
            let out = Provenance::one(dest);
            let function = self.subscribed_value(site.owner, known).origin;
            let receiver = self.subscribed_value(site.owner, receiver).origin;
            let args = args
                .locations()
                .map(|arg| self.subscribed_value(site.owner, arg))
                .collect::<Vec<_>>();
            let actuals = Actuals {
                site,
                receiver,
                function,
                args: &args,
                spread,
                reject: Some(out),
            };
            let result = self.invoke_known(actuals, role);
            self.store(site.owner, out, Selector::Fulfilled, Value::dynamic(result));
        }
        self.facts.origins.invoked.clear();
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
