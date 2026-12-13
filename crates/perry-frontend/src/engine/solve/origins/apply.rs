//! Instantiate the reachable part of an instance's graph at an executing call.
//! Code lookup, including looking up a witness, never imports a store.
use super::*;

mod site;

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
    read_edge: u32,
    actuals: Actuals<'a>,
    mapped: HashMap<OriginId, Option<Refs>>,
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
        let count = self.facts.origins.members(&refs).len();
        if count == 0 {
            return refs;
        }
        let mut mapped = Vec::with_capacity(count + usize::from(refs.is_open()));
        if refs.is_open() {
            mapped.push(Refs::UNKNOWN);
        }
        self.for_origins(refs, |solver, id| {
            mapped.push(solver.import_origin(app, id))
        });
        self.facts.origins.union(&mapped)
    }

    fn import_origin(&mut self, app: &mut Application<'_>, id: OriginId) -> Refs {
        let actuals = app.actuals;
        let reader = actuals.site.owner;
        if let Some(&mapped) = app.mapped.get(&id) {
            if let Some(refs) = mapped {
                return refs;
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
            return self.subscribed_value(reader, image).refs;
        }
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
                            let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
                            for &arg in actuals.args.iter().skip(start) {
                                self.store(reader, base, Selector::Element, arg);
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
                let object = self.facts.intern(dest);
                let base = Refs::one(object);
                app.mapped.insert(id, Some(base));
                self.transfer_slots(app, id, base);
                return base;
            }
            Origin::Load(site, key) => {
                app.mapped.insert(id, None);
                let bases = self.import_value(app, self.facts.origins.bases[&id]);
                let loaded = self.facts.load(
                    &mut self.subscriptions,
                    reader,
                    site.import(app.read_edge),
                    bases.refs,
                    key,
                );
                if let Some(&image) = self.facts.origins.images.get(&(app.read_edge, id)) {
                    self.facts.write_refs(image, loaded);
                    self.facts.values[image].refs
                } else {
                    loaded
                }
            }
        };
        app.mapped.insert(id, Some(refs));
        refs
    }

    fn invalidate_capture(&mut self, site: Site, key: Selector) {
        if let Selector::Capture(local) = key
            && let Operation::Expression(expr) | Operation::Generated(Some(expr), _) =
                site.operation
            && !matches!(
                self.inst_sites[site.owner]
                    .get(expr)
                    .and_then(|entry| entry.resolution),
                Some(SiteResolution::TimerStart { .. } | SiteResolution::PromiseReaction { .. })
            )
        {
            self.call_write(site.owner, expr, local);
        }
    }

    fn transfer_slots(&mut self, app: &mut Application<'_>, id: OriginId, base: Refs) {
        let caller = app.actuals.site.owner;
        self.subscriptions.read(caller, Fact::Origin(id));
        let mut rows = self.facts.origins.objects[id].slots;
        while let Some(row) = rows {
            let Projection { key, slot, next } = self.facts.origins.slots[row];
            rows = next;
            let value = self.import_value(app, slot);
            self.store(caller, base, key, value);
            if matches!(self.facts.origins.objects[id].name, Origin::Alloc(_)) {
                if let Selector::Field(_) = key
                    && self.types.is_nullish_only(value.ty)
                    && let Refs::Known(Members::One(object)) = base
                {
                    let target = self.facts.slot(Target::Named(object), key);
                    let stored = self.read_loc(target, caller);
                    if !self.types.accepts(value.ty, stored) {
                        self.facts.set(slot, Ty::DYNAMIC);
                    }
                }
                continue;
            }
            self.invalidate_capture(app.actuals.site, key);
            if key == Selector::Element {
                self.for_origins(base, |solver,id| {
                    if let Some(array) = solver.allocation_layout(id)
                        && let TyKind::Cell { loc, kind } = solver.types.kind(array)
                        && kind.is_array()
                    {
                        // Only an inferred element needs a recursive type equation.
                        // A shared allocation site alone cannot establish one.
                        let ty = if matches!(solver.types.kind(value.ty), TyKind::Cell { kind, .. } if kind.is_array())
                            && value.refs == Refs::one(id)
                        {
                            array
                        } else {
                            value.ty
                        };
                        solver.write_cell(loc, ty);
                    }
                });
            }
        }
    }

    fn apply_instance(&mut self, actuals: Actuals<'_>, role: usize, target: InstanceId) -> Refs {
        let site = actuals.site;
        let caller = site.owner;
        let edges = &mut self.facts.origins.edges;
        let key = Edge {
            caller,
            operation: site.operation,
            role,
            target,
        };
        let edge = edges.insert_full(key).0 as u32;
        // Recursive projections join their growing bases. Keep the actual
        // call site for allocations, even inside the same recursive body.
        let read_edge = if self.instances[caller].template == self.instances[target].template {
            edges
                .insert_full(Edge {
                    operation: Operation::Recursive,
                    ..key
                })
                .0 as u32
        } else {
            edge
        };
        let mut app = Application {
            edge,
            read_edge,
            actuals,
            mapped: HashMap::new(),
        };
        if self.instances[target].invocation.boxed() {
            for (slot, value) in self.instances[target]
                .activation
                .locations()
                .zip(actuals.args)
            {
                self.constrain_references(value.refs, self.facts[slot]);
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
            self.store(caller, Refs::UNKNOWN, key, stored);
            self.invalidate_capture(site, key);
        }
        let mut output = scope.outputs;
        while let Some(id) = output {
            let visibility = self.facts.origins.objects[id].visibility;
            output = visibility.next();
            let base = self.import_origin(&mut app, id);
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
            let promise = Refs::one(self.facts.intern(Origin::Alloc(site)));
            let ty = self.awaited_type(caller, result.ty);
            self.store(caller, promise, Selector::Fulfilled, Value { ty, ..result });
            self.store(caller, promise, Selector::Rejected, thrown);
            promise
        } else {
            if let Some(promise) = actuals.reject {
                self.store(caller, promise, Selector::Rejected, thrown);
            } else {
                self.raised.refs = self.facts.origins.join(self.raised.refs, thrown.refs);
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
            result.refs
        }
    }

    fn opaque_call(&mut self, actuals: Actuals<'_>) -> Refs {
        let owner = actuals.site.owner;
        let mut result = Refs::UNKNOWN;
        for refs in [actuals.receiver, actuals.function]
            .into_iter()
            .chain(actuals.args.iter().map(|arg| arg.refs))
        {
            self.expose(refs);
            result = self.facts.origins.join(result, refs);
        }
        self.note_element_write(Ty::DYNAMIC);
        if actuals.function.is_open() && actuals.receiver.is_open() {
            self.expose_all(owner);
        }
        let payload = Value {
            ty: Ty::DYNAMIC,
            refs: Refs::UNKNOWN,
        };
        self.store(owner, Refs::UNKNOWN, Selector::Any, payload);
        if let Some(promise) = actuals.reject {
            self.store(owner, promise, Selector::Rejected, payload);
        } else {
            self.raised.refs = self.facts.origins.join(self.raised.refs, result);
        }
        result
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
            Some(FunctionTarget::Boxed(_)) => {
                // A boxed dispatcher can still reach a specific guest closure.
                // Keep its writes and fresh allocations alongside the open arm.
                let mut refs = self.opaque_call(actuals);
                self.for_origins(actuals.function, |solver, id| {
                    if let Some(SiteResolution::Boxed { arm, .. }) = solver.allocation_site(id) {
                        let known = solver.apply_instance(
                            Actuals {
                                function: Refs::one(id),
                                ..actuals
                            },
                            role,
                            solver.boxed[arm].target,
                        );
                        refs = solver.facts.origins.join(refs, known);
                    }
                });
                refs
            }
            None => Refs::EMPTY,
        }
    }
}
