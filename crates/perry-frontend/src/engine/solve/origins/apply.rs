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

struct Application<'a> {
    edge: EdgeId,
    read_edge: EdgeId,
    actuals: Actuals<'a>,
    mapped: FxHashMap<OriginId, Option<Provenance>>,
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
        );
    }

    pub(super) fn subscribed_value(&mut self, reader: InstanceId, loc: LocId) -> Value {
        self.subscriptions.read(reader, Fact::Storage(loc));
        self.facts.values[loc]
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
        if let Provenance::Known(Members::One(id)) = origin {
            return self.import_object(app, id);
        }
        if origin.members() == Members::Empty {
            return origin;
        }
        let mut mapped = Vec::new();
        if origin.is_open() {
            mapped.push(Provenance::UNKNOWN);
        }
        self.for_origins(origin, |solver, id| {
            mapped.push(solver.import_object(app, id))
        });
        self.facts.origins.union(&mapped)
    }

    fn import_object(&mut self, app: &mut Application<'_>, id: OriginId) -> Provenance {
        let actuals = app.actuals;
        let reader = actuals.site.owner;
        if let Some(&mapped) = app.mapped.get(&id) {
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
            Origin::Input(instance, port) => {
                let edge = self.facts.origins.edges[app.edge];
                debug_assert_eq!(instance, edge.target);
                match port {
                    Port::Rest(i) => {
                        let site = Site::new(instance, Operation::Rest).import(app.edge);
                        let base = self.facts.allocation(site);
                        let start = actuals.spread.map_or(i as usize, |s| s.min(i as usize));
                        for &arg in actuals.args.iter().skip(start) {
                            self.store(reader, base, Selector::Element, arg);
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
                    Port::Function(_) => self.facts.input(reader, port),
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
                }
            }
            Origin::Alloc(site) => {
                let base = self.facts.allocation(site.import(app.edge));
                app.mapped.insert(id, Some(base));
                self.transfer_slots(app, id, base);
                return base;
            }
            Origin::Load(site, key, bases) => {
                app.mapped.insert(id, None);
                self.subscriptions.read(reader, Fact::Origin(id));
                let bases = self.import_origin(app, bases);
                let loaded = self.facts.load(
                    &mut self.subscriptions,
                    reader,
                    site.import(app.read_edge),
                    bases,
                    key,
                );
                if let Some(&image) = self.facts.origins.images.get(&(app.read_edge, id)) {
                    self.facts.write_origin(image, loaded);
                    self.facts.values[image].origin
                } else {
                    loaded
                }
            }
        };
        app.mapped.insert(id, Some(origin));
        origin
    }

    fn invalidate_store(&mut self, site: Site, key: Selector) {
        use super::super::writes::Write;
        if let Operation::Expression(expr) | Operation::Generated(Some(expr), _) = site.operation
            && !matches!(
                self.inst_sites[site.owner]
                    .get(expr)
                    .and_then(|entry| entry.resolution),
                Some(SiteResolution::TimerStart { .. } | SiteResolution::PromiseReaction { .. })
            )
        {
            let write = match key {
                Selector::Capture(local) => Write::Local(self.index.locals.rows[local].id),
                Selector::Field(_) | Selector::Index => Write::Heap,
                Selector::Any => Write::Reentry,
                _ => return,
            };
            self.record_write(site.owner, expr, write);
        }
    }

    fn transfer_slots(&mut self, app: &mut Application<'_>, id: OriginId, base: Provenance) {
        let caller = app.actuals.site.owner;
        self.subscriptions.read(caller, Fact::Origin(id));
        let mut rows = self.facts.origins.objects[id].slots;
        while let Some(row) = rows {
            let Projection { key, slot, next } = self.facts.origins.slots[row];
            rows = next;
            if key == Selector::Methods {
                let sources = self.intrinsic_methods(caller, base);
                self.facts.write_origin(slot, sources);
                continue;
            }
            if let Selector::Lookup(name) = key {
                if !self.field_absent(caller, base, name) {
                    self.facts
                        .write_slot(self.types, slot, Value::scalar(Ty::DYNAMIC));
                }
                continue;
            }
            let value = self.import_value(app, slot);
            self.store(caller, base, key, value);
            if matches!(self.facts.origins.objects[id].name, Origin::Alloc(_)) {
                if matches!(
                    key,
                    Selector::Field(_) | Selector::CollectionKey | Selector::CollectionValue
                ) && !matches!(self.allocation_site(id), Some(SiteResolution::ClassNew(_)))
                    && let Provenance::Known(Members::One(object)) = base
                {
                    let needed = self.field_layout(caller, object, key, value.ty);
                    if needed != value.ty {
                        self.write_loc(slot, needed);
                    }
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

    fn apply_instance(
        &mut self,
        actuals: Actuals<'_>,
        role: usize,
        target: InstanceId,
    ) -> Provenance {
        let site = actuals.site;
        let caller = site.owner;
        let edges = &mut self.facts.origins.edges;
        let key = Edge {
            caller,
            operation: site.operation,
            role,
            target,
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
        if scope.unrestricted {
            self.expose_all(caller);
        }
        let mut rows = scope.residual;
        while let Some(row) = rows {
            let Projection { key, slot, next } = self.facts.origins.slots[row];
            rows = next;
            let stored = self.import_value(&mut app, slot);
            self.store(caller, Provenance::UNKNOWN, key, stored);
            self.invalidate_store(site, key);
        }
        let mut output = scope.outputs;
        while let Some(id) = output {
            let visibility = self.facts.origins.objects[id].visibility;
            output = visibility.next();
            let base = self.import_object(&mut app, id);
            if visibility.exposed() {
                self.expose(base);
            }
            if self.facts.origins.outward(id).is_some() {
                self.transfer_slots(&mut app, id, base);
            }
        }
        let result = self.import_value(&mut app, self.instances[target].return_loc);
        let thrown = self.import_value(&mut app, self.instances[target].throw_loc);
        let view = self.index.view(self.instances[target].template);
        if view.is_async {
            let site = Site::new(target, Operation::Promise).import(edge);
            let promise = self.facts.allocation(site);
            let ty = self.awaited_type(caller, result.ty);
            self.constrain_record(caller, result.origin, ty);
            self.store(caller, promise, Selector::Fulfilled, Value { ty, ..result });
            self.store(caller, promise, Selector::Rejected, thrown);
            promise
        } else {
            if let Some(promise) = actuals.reject {
                self.store(caller, promise, Selector::Rejected, thrown);
            } else {
                self.raised.origin = self.facts.origins.join(self.raised.origin, thrown.origin);
            }
            if let TemplateKind::PromiseResolve(_) | TemplateKind::PromiseReject(_) = view.kind {
                let key = if matches!(view.kind, TemplateKind::PromiseResolve(_)) {
                    Selector::Fulfilled
                } else {
                    Selector::Rejected
                };
                self.store(
                    caller,
                    actuals.function,
                    key,
                    actuals
                        .args
                        .first()
                        .copied()
                        .unwrap_or(Value::scalar(Ty::VOID)),
                );
            }
            self.constrain_record(caller, result.origin, result.ty);
            result.origin
        }
    }

    fn opaque_call(&mut self, actuals: Actuals<'_>) -> Provenance {
        let owner = actuals.site.owner;
        self.invalidate_store(actuals.site, Selector::Any);
        let mut result = Provenance::UNKNOWN;
        for origin in [actuals.receiver, actuals.function]
            .into_iter()
            .chain(actuals.args.iter().map(|arg| arg.origin))
        {
            self.expose(origin);
            result = self.facts.origins.join(result, origin);
        }
        self.note_element_write(Ty::DYNAMIC);
        if actuals.function.is_open() && actuals.receiver.is_open() {
            self.expose_all(owner);
        }
        let payload = Value::dynamic(Provenance::UNKNOWN);
        self.store(owner, Provenance::UNKNOWN, Selector::Any, payload);
        if let Some(promise) = actuals.reject {
            self.store(owner, promise, Selector::Rejected, payload);
        } else {
            self.raised.origin = self.facts.origins.join(self.raised.origin, result);
        }
        result
    }

    /// Only the identity of a frozen built-in crosses back into a shared body.
    /// Guest closures keep the allocation that supplies their environment.
    fn intrinsic_methods(&mut self, reader: InstanceId, functions: Provenance) -> Provenance {
        let mut sources = Provenance::EMPTY;
        self.for_origins(functions, |solver, id| {
            let targets = match solver.facts.origins.objects[id].name {
                Origin::Input(_, Port::Function(arm))
                    if matches!(
                        solver.index.view(solver.boxed[arm].identity.template).kind,
                        TemplateKind::Builtin(_)
                    ) =>
                {
                    Provenance::one(id)
                }
                Origin::Input(_, Port::Function(_)) | Origin::Alloc(_) => return,
                _ => {
                    let slot = solver.facts.slot(Target::Named(id), Selector::Methods);
                    solver.subscribed_value(reader, slot).origin
                }
            };
            sources = solver.facts.origins.join(sources, targets);
        });
        sources
    }

    fn apply_boxed(
        &mut self,
        actuals: Actuals<'_>,
        role: usize,
        mut origin: Provenance,
    ) -> Provenance {
        let methods = self.intrinsic_methods(actuals.site.owner, actuals.function);
        let sources = self.facts.origins.join(actuals.function, methods);
        self.for_origins(sources, |solver, id| {
            let arm = match solver.facts.origins.objects[id].name {
                Origin::Input(_, Port::Function(arm)) => arm,
                _ => match solver.allocation_site(id) {
                    Some(SiteResolution::Boxed { arm, .. }) => arm,
                    _ => return,
                },
            };
            let known = solver.apply_instance(
                Actuals {
                    function: Provenance::one(id),
                    ..actuals
                },
                role,
                solver.boxed[arm].target,
            );
            origin = solver.facts.origins.join(origin, known);
        });
        origin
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
                let origin = self.opaque_call(actuals);
                self.apply_boxed(actuals, role, origin)
            }
            None => Provenance::EMPTY,
        }
    }
}
