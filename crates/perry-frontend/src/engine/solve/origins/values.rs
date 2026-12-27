//! Transfer evaluated operands in source order.
use super::*;

#[derive(Clone, Copy)]
enum CopyMode<'a> {
    Assign,
    Spread(&'a [String]),
    Define,
    Describe,
}

// ToPropertyDescriptor reads flags too. Only these three fields carry origins.
const DESCRIPTOR_FIELDS: [(&str, Option<Part>); 6] = [
    ("enumerable", None),
    ("configurable", None),
    ("value", Some(Data)),
    ("writable", None),
    ("get", Some(Getter)),
    ("set", Some(Setter)),
];

impl<'h> Solver<'h, '_> {
    /// Operands are the evaluated values of this invocation of evaluate_body.
    /// No lookup re-evaluates an expression or infers identity from its type.
    pub(in crate::engine::solve) fn operand(&self, expr: &Expr) -> Value {
        self.index
            .expressions
            .index(expr)
            .and_then(|id| self.observations.operand(id))
            .unwrap_or(Value::pending(Ty::BOTTOM))
    }

    pub(super) fn input_at(&self, site: Site, expr: &Expr) -> Value {
        if let Operation::Keyed(index, Property::Field(key)) = site.operation
            && let Some(keys) = self.enumeration(expr)
            && let Some(active) = self.observations.alternatives.get(index)
            && keys.binding == active.binding
            && let Some(&v) = lookup(&self.observations.entries[keys.entries], key)
        {
            return v;
        }
        self.operand(expr)
    }

    pub(in crate::engine::solve) fn step_result(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
    ) -> Provenance {
        let Some(index) = self.index.expressions.index(expr) else {
            return Provenance::UNKNOWN;
        };
        self.iteration_result(Site::new(inst, Operation::Step(index)), self.operand(expr))
    }

    pub(super) fn iteration_result(&mut self, site: Site, value: Value) -> Provenance {
        let result = self.facts.allocation(site);
        let field = Member(Data, Property::Field(self.types.intern_name("value")));
        self.store(site.owner, result, field, value);
        result
    }

    pub(super) fn iterator_item(
        &mut self,
        site: Site,
        source: Value,
        view: Option<perry_mir::iteration::IteratorView>,
    ) -> Provenance {
        use perry_mir::iteration::IteratorView;
        let view = view.or_else(|| {
            let ty = self.types.strip_nullish(source.ty).0;
            self.collection_kind(ty)
                .map(|k| IteratorView::Collection(k.default_view()))
        });
        let item = match view {
            Some(IteratorView::Collection(view)) => {
                let fields = Selector::COLLECTION.map(|key| self.load(site, source.origin, key));
                view.project(fields)
            }
            Some(IteratorView::Array(method)) => method.project([
                Provenance::EMPTY,
                self.load(site, source.origin, Member(Data, Property::Element)),
            ]),
            None => {
                let item = self.load(site, source.origin, Member(Data, Property::Element));
                let next = self.implicit_next(site.owner, source.origin, self.iterator_key);
                return self.facts.origins.join(item, next);
            }
        };
        item.materialize(std::convert::identity, |parts| {
            let Some(index) = site.expression() else {
                return Provenance::UNKNOWN;
            };
            let pair = self
                .facts
                .allocation(Site::new(site.owner, Operation::Pair(index)));
            for (i, origin) in parts.into_iter().enumerate() {
                self.store(
                    site.owner,
                    pair,
                    Member(Data, Property::item(i)),
                    Value::dynamic(origin),
                );
            }
            pair
        })
    }

    pub(super) fn binding_origin(&mut self, inst: InstanceId, local: LocalIdx) -> Provenance {
        if self.instances[inst].template == self.index.locals.rows[local].owner {
            self.facts
                .allocation(Site::new(inst, Operation::Binding(local)))
        } else {
            self.facts.input(inst, Port::Binding(local))
        }
    }

    pub(super) fn receiver_origin(&mut self, owner: InstanceId) -> Provenance {
        let input = self.facts.input(owner, Port::Receiver);
        let instance = &self.instances[owner];
        if let TemplateKind::ClassConstructor(class) = self.index.view(instance.template).kind
            && crate::source::has_parent(self.index.class(class).declaration)
        {
            let returned = self.subscribed_value(owner, instance.return_loc).0.origin;
            return self.facts.origins.join(input, returned);
        }
        input
    }

    fn closure_origin(&mut self, site: Site, resolution: Option<SiteResolution>) -> Provenance {
        let (base, template) = match resolution {
            Some(SiteResolution::Boxed { arm, .. }) => {
                let template = self.boxed[arm].identity.template;
                let origin = if self.index.view(template).kind.shared_function() {
                    self.facts.input(site.owner, Port::Function(arm))
                } else {
                    self.facts.allocation(site)
                };
                (origin, template)
            }
            Some(SiteResolution::Closure(identity)) => {
                (self.facts.allocation(site), identity.template)
            }
            _ => return self.facts.allocation(site),
        };
        for local in self.index.closure_references(template) {
            let origin = self.binding_origin(site.owner, local);
            self.store(
                site.owner,
                base,
                Selector::Binding(local),
                Value::dynamic(origin),
            );
        }
        if self.index.view(template).captures_this {
            let origin = self.receiver_origin(site.owner);
            self.store(site.owner, base, Selector::This, Value::dynamic(origin));
        }
        base
    }

    /// Only actual values can settle to open. Layouts, suspended images and
    /// reserved but unwritten slots are outside this domain.
    pub(in crate::engine::solve) fn settle_references(&mut self) -> bool {
        let live = self.live_instances(|_| {});
        let frames = self
            .instances
            .iter_enumerated()
            .filter(|(id, _)| live.contains(id.index()))
            .flat_map(|(_, inst)| {
                inst.activation
                    .locations()
                    .chain([inst.return_loc, inst.throw_loc])
            });
        let slots = self
            .facts
            .origins
            .objects
            .iter()
            .filter(|object| live.contains(self.facts.origins.owner(object.name).index()))
            .flat_map(|object| {
                self.facts
                    .origins
                    .entries(object.slots)
                    .map(|(_, slot)| slot)
            });
        let pending: Vec<_> = frames
            .chain(slots)
            .filter(|&loc| {
                let Value { ty, origin } = self.facts.values[loc];
                origin == Provenance::Pending
                    && ty != Ty::BOTTOM
                    && self.types.may_reference(ty)
                    && self.facts.subscriptions.observed(Fact::Storage(loc))
            })
            .collect();
        for &loc in &pending {
            self.facts.write_origin(loc, Provenance::UNKNOWN);
        }
        !pending.is_empty()
    }

    pub(in crate::engine::solve) fn seed_inputs(&mut self, inst: InstanceId) {
        let view = self.index.view(self.instances[inst].template);
        if let Some([_, _, sent, _]) = view.generator_controls
            && let Some(local) = self.index.local_idx(sent)
        {
            let argument = self.facts.input(inst, Port::Parameter(1));
            self.bind_value(inst, local, Value::dynamic(argument));
        }
        // Private entry arrays never alias guest arrays. Only keys and values escape.
        if matches!(view.property_call, Some(PropertyCall::MapGet)) {
            let receiver = self.receiver_origin(inst);
            let value = self.load(
                Site::new(inst, Operation::MapValue),
                receiver,
                Selector::CollectionValue,
            );
            self.facts
                .write_origin(self.instances[inst].return_loc, value);
        }
        if let Some(ArgumentsUse::Object(id)) = view.arguments
            && let Some(local) = self.index.local_idx(id)
        {
            let args = self.facts.input(inst, Port::Pack(ArgumentPack::All));
            self.bind_value(inst, local, Value::dynamic(args));
        }
        for (i, param) in (u32::from(view.next_only())..).zip(view.source_params()) {
            let Some(local) = self.index.local_idx(param.id) else {
                continue;
            };
            let Some(loc) = self.local_location(inst, local) else {
                continue;
            };
            let ty = self.read_slot(inst, loc);
            if ty == Ty::BOTTOM {
                continue;
            }
            let slot = view
                .property_call
                .and_then(|call| call.write_slot(i as usize));
            let origin = if self.types.may_reference(ty) {
                let port = if param.is_rest {
                    Port::Pack(ArgumentPack::Rest {
                        first: i,
                        slot: loc,
                    })
                } else {
                    Port::Parameter(i)
                };
                self.facts.input(inst, port)
            } else if ty == Ty::STRING
                || matches!(view.kind,TemplateKind::ClassConstructor(class) if self.index.class(class).direct_constructor)
            {
                Provenance::Parameter(i)
            } else if slot.is_some() {
                Provenance::EMPTY
            } else {
                continue;
            };
            if i == 0 && matches!(view.property_call, Some(PropertyCall::Assign)) {
                self.sparse_array(inst, origin);
            }
            let value = Value { ty, origin };
            self.bind_value(inst, local, value);
            if let Some(slot) = slot {
                let receiver = self.receiver_origin(inst);
                self.store(inst, receiver, slot, value);
            }
        }
    }

    pub(in crate::engine::solve) fn store_initial_field(
        &mut self,
        owner: InstanceId,
        name: &str,
        value: Value,
    ) {
        let key = Member(Data, Property::Field(self.types.intern_name(name)));
        let base = self.facts.input(owner, Port::Receiver);
        self.store(owner, base, key, value);
    }

    pub(in crate::engine::solve) fn bind_value(
        &mut self,
        inst: InstanceId,
        local: LocalIdx,
        mut value: Value,
    ) {
        let info = self.index.locals.rows[local];
        if info.flags.contains(LocalFlags::STATIC_FIELD) {
            return;
        }
        // A saved opaque value has a stable name even when its source
        // is unknown. Further aliases keep this name along with the open bit.
        if value.origin.is_open() {
            let external = self
                .facts
                .allocation(Site::new(inst, Operation::External(local)));
            value.origin = self.facts.origins.join(value.origin, external);
        }
        if let Some(base) = self.captured_binding(inst, local) {
            self.store(inst, base, Selector::Capture(local), value);
        }
        if info.owner == self.instances[inst].template
            && let Some(loc) = self.local_location(inst, local)
        {
            self.facts.write_origin(loc, value.origin);
        }
    }

    fn captured_binding(&mut self, inst: InstanceId, local: LocalIdx) -> Option<Provenance> {
        let info = self.index.locals.rows[local];
        (info.captured() || info.owner != self.instances[inst].template)
            .then(|| self.binding_origin(inst, local))
    }

    fn local_origin(&mut self, site: Site, id: LocalId) -> Provenance {
        let Some(local) = self.index.local_idx(id) else {
            return Provenance::UNKNOWN;
        };
        if let Some(base) = self.captured_binding(site.owner, local) {
            return self.load(site, base, Selector::Capture(local));
        }
        let Some(loc) = self.local_location(site.owner, local) else {
            return Provenance::UNKNOWN;
        };
        self.subscribed_value(site.owner, loc).0.origin
    }

    pub(super) fn spread_element(&mut self, site: Site, source: &Expr) -> Value {
        let from = self.input_at(site, source);
        let origin = self.iterator_item(site, from, None);
        let ty = self.listed_element(from.ty).unwrap_or(Ty::BOTTOM);
        Value { ty, origin }
    }

    pub(super) fn listed_element(&mut self, list: Ty) -> Option<Ty> {
        let stored = self.settled(list);
        self.types.listed(stored)
    }

    fn load_field(&mut self, site: Site, object: Provenance, name: &str) -> Provenance {
        let key = Member(Data, Property::Field(self.types.intern_name(name)));
        self.load(site, object, key)
    }

    /// The error at `error` takes the `cause` that its constructor finds in `options`.
    pub(super) fn adopt_cause(&mut self, site: Site, error: Provenance, options: Value) {
        let key = Property::Field(self.types.intern_name("cause"));
        let cause = self.property_access(site, options.origin, options, key, PropertyOp::Get);
        self.store(site.owner, error, Member(Data, key), Value::dynamic(cause));
    }

    fn store_field(&mut self, site: Site, object: Provenance, name: &str, value: Value) {
        let key = Member(Data, Property::Field(self.types.intern_name(name)));
        self.store(site.owner, object, key, value);
    }

    fn stored_items(&mut self, site: Site, base: Provenance, items: &[Expr], tuple: bool) {
        for (i, item) in items.iter().enumerate() {
            let key = if tuple {
                Member(Data, Property::item(i))
            } else {
                Member(Data, Property::Element)
            };
            self.store(site.owner, base, key, self.input_at(site, item));
        }
    }

    pub(in crate::engine::solve) fn bind_keys(
        &mut self,
        local: LocalIdx,
        expr: &Expr,
        source: KeySource,
    ) -> Provenance {
        let item = self.operand(expr);
        let (origin, mut entries) = match source {
            KeySource::Element(owner) => {
                let Some(index) = self.index.expressions.index(expr) else {
                    return Provenance::UNKNOWN;
                };
                let site = Site::new(owner, Operation::Expression(index));
                let origin = self.iterator_item(site, item, None);
                if self.index.locals.rows[local].reassigned() {
                    return origin;
                }
                let keys: Option<Vec<_>> = match expr {
                    Expr::Array(items, _) => items
                        .iter()
                        .map(|item| match item {
                            Expr::String(name) => Some(self.types.intern_name(name)),
                            _ => None,
                        })
                        .collect(),
                    Expr::ObjectKeys(object) | Expr::ObjectGetOwnPropertyNames(object)
                        if self.operand(object).origin != Provenance::EMPTY =>
                    {
                        self.copy_keys(owner, self.operand(object))
                            .into_keys()
                            .filter(|key| !matches!(key, Property::AnySymbol | Property::Symbol(_)))
                            .map(|key| match key {
                                Property::Field(name) => Some(name),
                                _ => None,
                            })
                            .collect()
                    }
                    _ => None,
                };
                let Some(keys) = keys else { return origin };
                let entries = keys
                    .into_iter()
                    .map(|name| {
                        let ty = self
                            .types
                            .literal(self.ctx, self.types.name_str(name).to_owned());
                        (name, Value::scalar(ty))
                    })
                    .collect::<Vec<_>>();
                (origin, entries)
            }
            KeySource::Initializer
                if matches!(
                    self.index.locals.expression(expr),
                    Some(hir_compat::RecordExpr::Payload(..))
                ) =>
            {
                if item.origin.is_open() {
                    return item.origin;
                }
                let mut entries = Vec::new();
                for obj in self.facts.origins.ids(item.origin) {
                    let Origin::Alloc(Site {
                        operation: Operation::Keyed(_, Property::Field(key)),
                        ..
                    }) = self.facts.origins.objects[obj].name
                    else {
                        return item.origin;
                    };
                    entries.push((
                        key,
                        Value {
                            origin: Provenance::one(obj),
                            ..item
                        },
                    ));
                }
                if entries.is_empty() && item.origin != Provenance::Pending {
                    return item.origin;
                }
                (item.origin, entries)
            }
            KeySource::Initializer => {
                if let Some(keys) = self.enumeration(expr) {
                    self.observations.bindings.set(local, keys);
                }
                return item.origin;
            }
        };
        entries.sort_unstable_by_key(|&(key, _)| key);
        if matches!(source, KeySource::Initializer)
            && entries
                .chunk_by(|a, b| a.0 == b.0)
                .any(|same| same.len() > 1)
        {
            return origin;
        }
        let entries = self.observations.entries.extend(entries);
        self.observations.bindings.set(
            local,
            Iteration {
                binding: local,
                entries,
            },
        );
        origin
    }

    fn enumeration(&self, expr: &Expr) -> Option<Iteration> {
        match expr {
            Expr::LocalGet(id) => self.observations.bindings.get(self.index.local_idx(*id)?),
            _ => self
                .observations
                .alternatives
                .get(self.index.expressions.index(expr)?),
        }
        .copied()
    }

    pub(super) fn at_expression(
        &mut self,
        owner: InstanceId,
        index: ExprIdx,
        expr: &Expr,
        mut visit: impl FnMut(&mut Self, Site) -> Value,
    ) -> Provenance {
        let mut keys = None;
        if self.observations.bindings.iter().next().is_some() {
            perry_hir::walker::walk_expr_children(expr, &mut |child| {
                if keys.is_none() {
                    keys = self.enumeration(child);
                }
            });
        }
        let Some(keys) = keys else {
            return visit(self, Site::new(owner, Operation::Expression(index))).origin;
        };
        self.observations.alternatives.set(index, keys);
        let mut results = Vec::new();
        while let Some(&(name, _)) = self.observations.entries[keys.entries].get(results.len()) {
            let site = Site::new(owner, Operation::Keyed(index, Property::Field(name)));
            results.push((name, visit(self, site)));
        }
        let entries = self.observations.entries.extend(results);
        self.observations
            .alternatives
            .set(index, Iteration { entries, ..keys });
        self.facts.origins.union(
            self.observations.entries[entries]
                .iter()
                .map(|(_, v)| &v.origin),
        )
    }

    fn copy_keys(
        &mut self,
        reader: InstanceId,
        from: Value,
    ) -> indexmap::IndexMap<Property, (Ty, inventory::Parts), FxBuildHasher> {
        let mut fields = indexmap::IndexMap::<_, _, FxBuildHasher>::default();
        for source in self.types.alternatives(from.ty).to_vec() {
            let entries = match self.types.layout(source) {
                Some(Layout::Dictionary(item)) => Some((Property::Index, item)),
                _ => None,
            };
            let props = self.object_props_of(source).unwrap_or_default();
            let props = props.into_iter().map(|p| (Property::Field(p.name), p.ty));
            for (key, ty) in props.chain(entries) {
                let (known, parts) = fields
                    .entry(key)
                    .or_insert((Ty::BOTTOM, inventory::Parts::default()));
                *known = self.types.join(*known, ty);
                parts.include(Data);
            }
        }
        let inspected = self.inspect_properties(reader, from.origin, Inventory::Own);
        for &(part, key) in inspected.keys {
            let (ty, parts) = fields
                .entry(key)
                .or_insert((Ty::DYNAMIC, inventory::Parts::default()));
            parts.include(part);
            if part != Data {
                *ty = Ty::DYNAMIC;
            }
        }
        fields
    }

    pub(super) fn note_assignment(&mut self, reader: InstanceId, source: Value) {
        if self.runs_natively(reader) || !self.may_be_object(source.ty) {
            return;
        }
        // A structural type can hide extra keys. The literal site survives call
        // substitution, and its own-property inventory tracks writes through aliases.
        if let Provenance::Known(Members::One(id)) = source.origin
            && let Origin::Alloc(site) = self.facts.origins.objects[id].name
            && let Some(index) = site.expression()
            && self.facts.origins.literals.contains(index.index())
        {
            let keys = self
                .inspect_properties(reader, source.origin, Inventory::Own)
                .keys
                .to_vec();
            for (_, key) in keys {
                self.facts.modified(Change::Protocol, key);
            }
        } else {
            self.facts.modified(Change::Protocol, Property::Any);
        }
    }

    fn copy_fields(
        &mut self,
        reader: InstanceId,
        index: ExprIdx,
        to: Provenance,
        from: Value,
        mode: CopyMode<'_>,
    ) {
        let fields = self.copy_keys(reader, from);
        for (k, (ty, parts)) in fields {
            if let CopyMode::Spread(excluded) = mode
                && let Property::Field(name) = k
                && excluded.iter().any(|key| key == self.types.name_str(name))
            {
                continue;
            }
            let site = Site::new(
                reader,
                match mode {
                    CopyMode::Describe | CopyMode::Define => Operation::Keyed(index, k),
                    _ => Operation::Expression(index),
                },
            );
            let value = match mode {
                CopyMode::Describe => {
                    Value::dynamic(self.literal_descriptor(site, from.origin, parts, |part| {
                        Selector::Enumerated(part, k)
                    }))
                }
                _ => Value {
                    ty,
                    origin: self.property_access(
                        site,
                        from.origin,
                        from,
                        k,
                        PropertyOp::Copy(parts),
                    ),
                },
            };
            match mode {
                CopyMode::Assign => {
                    if self.affects_array(k) {
                        self.sparse_array(reader, to);
                    }
                    self.property_access(site, to, Value::dynamic(to), k, PropertyOp::Set(value));
                }
                CopyMode::Define => self.define(site, Value::dynamic(to), k, value),
                CopyMode::Spread(_) | CopyMode::Describe => {
                    self.store(reader, to, Member(Data, k), value)
                }
            }
        }
    }

    pub(in crate::engine::solve) fn complete_value(
        &mut self,
        owner: InstanceId,
        expr: &'h Expr,
        mut ty: Ty,
    ) -> Value {
        let Some(index) = self.index.expressions.index(expr) else {
            return Value::pending(ty);
        };
        let resolution = self.inst_sites[owner]
            .get(index)
            .and_then(|entry| entry.resolution);
        let origin = self.at_expression(owner, index, expr, |solver, site| {
            solver.transfer_operand(site, index, expr, ty, resolution)
        });
        if let Provenance::Field(base, name) = origin
            && let TyKind::Union(arms) = self.types.kind(ty)
            && !self.types.may_reference(ty)
            && let Some(scalar) = self.read_scalar(owner, base, name)
            && self.types.ty_slice(arms).contains(&scalar)
        {
            self.inst_sites[owner]
                .entry(index, SiteEntry::default)
                .narrowed = Some(scalar);
            ty = scalar;
        }
        if !self.index.in_runtime(self.instances[owner].template)
            && self.array_annotation(ty)
            && self.facts.array_boundary(owner, origin)
        {
            self.push_element(ty, Ty::DYNAMIC);
            self.record_coercion(owner, expr, ty, Ty::DYNAMIC);
            let entry = self.inst_sites[owner].entry(index, SiteEntry::default);
            // A list has no storage for sparse items.
            if matches!(
                expr,
                Expr::Array(..) | Expr::ArraySpread(_) | Expr::New { .. }
            ) {
                entry.resolution = Some(SiteResolution::ResultType(Ty::DYNAMIC));
            } else {
                entry.protocol = true;
            }
            ty = Ty::DYNAMIC;
        }
        self.constrain_references(origin, ty);
        self.note_receiver(owner, expr, ty);
        let value = Value { ty, origin };
        let observed = &mut self.observations;
        if observed.operands.slot(index).replace(value).is_none() {
            observed.evaluated.push(index);
        }
        value
    }

    fn transfer_operand(
        &mut self,
        site: Site,
        index: ExprIdx,
        expr: &'h Expr,
        ty: Ty,
        resolution: Option<SiteResolution>,
    ) -> Value {
        if let Some((_, _, Some(value))) = hir_compat::checked_local(expr) {
            return self.input_at(site, value);
        }
        if let Some(value) = self.reaching_value(site, expr, ty) {
            return value;
        }
        let origin = match self.apply_site(site, index, resolution, expr, ty) {
            Some(read @ Provenance::Field(..)) => read,
            Some(_) if ty != Ty::BOTTOM && !self.types.may_reference(ty) => Provenance::EMPTY,
            Some(origin) => origin,
            None if ty != Ty::BOTTOM
                && (matches!(expr, Expr::Closure { .. } | Expr::FuncRef(_))
                    || matches!(resolution, Some(SiteResolution::Boxed { .. }))) =>
            {
                self.closure_origin(site, resolution)
            }
            None => self.expression_origin(site, index, expr, ty),
        };
        Value { ty, origin }
    }

    fn read_scalar(&mut self, reader: InstanceId, bases: Members, name: NameId) -> Option<Ty> {
        let key = Member(Data, Property::Field(name));
        let mut scalar = None;
        let mut ids = bases.walk();
        while let Some(base) = ids.next(&self.facts.origins.sets) {
            let object = &self.facts.origins.objects[base];
            let SiteResolution::ClassNew(class) = self.allocation_site(base)? else {
                return None;
            };
            let instance = &self.class_insts[class];
            if object.visibility.exposed()
                || instance.mode.reflective()
                || !self.index.class(instance.class).direct_constructor
            {
                return None;
            }
            let (_, mut fields) =
                self.facts
                    .projections(self.types, reader, Target::Named(base), key);
            let (field, value) = fields.next()?;
            if field != key || fields.next().is_some() {
                return None;
            }
            let ty = self.types.widened(value.ty);
            if !matches!(ty, Ty::NUMBER | Ty::STRING | Ty::BOOLEAN | Ty::BIGINT)
                || scalar.is_some_and(|seen| seen != ty)
            {
                return None;
            }
            scalar = Some(ty);
        }
        scalar
    }

    pub(in crate::engine::solve) fn constrain_references(&mut self, origin: Provenance, view: Ty) {
        if !matches!(self.types.layout(view), Some(Layout::Array(_))) {
            return;
        }
        self.for_origins(origin, |solver, id| {
            if let Some(layout) = solver.allocation_layout(id) {
                solver.types.connect(view, layout);
            }
        });
    }

    /// All contexts of a site share one emitted instruction.
    pub(super) fn allocation_site(&self, id: OriginId) -> Option<SiteResolution> {
        let Origin::Alloc(site) = self.facts.origins.objects[id].name else {
            return None;
        };
        let index = site.expression()?;
        self.inst_sites[site.owner].get(index)?.resolution
    }

    pub(super) fn created_data(&self, id: OriginId) -> Option<DataSource> {
        match self.allocation_site(id)? {
            SiteResolution::DynamicData(source) => Some(source),
            _ => None,
        }
    }

    pub(super) fn allocation_record(&self, id: OriginId) -> Option<Ty> {
        let Origin::Alloc(site) = self.facts.origins.objects[id].name else {
            return None;
        };
        self.inst_sites[site.owner].get(site.expression()?)?.object
    }

    pub(super) fn allocation_layout(&mut self, id: OriginId) -> Option<Ty> {
        if let Origin::Alloc(Site {
            operation: Operation::Pack(ArgumentPack::Rest { slot, .. }),
            ..
        }) = self.facts.origins.objects[id].name
        {
            let ty = self.held(slot);
            return Some(self.types.strip_nullish(ty).0);
        }
        match self.allocation_site(id)? {
            SiteResolution::TypedArray(ty) => Some(ty),
            _ => None,
        }
    }

    fn object_coercion(&mut self, site: Site, source: Provenance) -> Provenance {
        let fresh = self.facts.allocation(site);
        self.facts.origins.join(source, fresh)
    }

    fn define(&mut self, site: Site, target: Value, k: Property, descriptor: Value) {
        if !self.runs_natively(site.owner) {
            self.mutate(
                site.owner,
                target,
                Selector::Reconfigured(k),
                Value::scalar(Ty::VOID),
            );
        }
        for (field, part) in DESCRIPTOR_FIELDS {
            if let Some(ty) = builtins::property_type(self.types, descriptor.ty, field) {
                let field = self.types.intern_name(field);
                if descriptor.ty == Ty::DYNAMIC
                    && !self.has_property(site.owner, descriptor.origin, Probe::Field(field))
                {
                    continue;
                }
                let name = Property::Field(field);
                let origin = self.property_access(
                    site,
                    descriptor.origin,
                    descriptor,
                    name,
                    PropertyOp::Get,
                );
                if let Some(part) = part {
                    self.mutate(site.owner, target, Member(part, k), Value { ty, origin });
                }
            }
        }
    }

    fn literal_descriptor(
        &mut self,
        site: Site,
        base: Provenance,
        parts: inventory::Parts,
        slot: impl Fn(Part) -> Selector,
    ) -> Provenance {
        let descriptor = self.facts.allocation(site);
        for (field, part) in DESCRIPTOR_FIELDS {
            let Some(part) = part else { continue };
            if !base.is_open() && base != Provenance::EMPTY && !parts.reflects_field(part) {
                continue;
            }
            let origin = self.load(site, base, slot(part));
            let dest = Member(Data, Property::Field(self.types.intern_name(field)));
            self.store(site.owner, descriptor, dest, Value::dynamic(origin));
        }
        descriptor
    }

    fn intrinsic_origin<'e>(
        &mut self,
        site: Site,
        index: ExprIdx,
        op: perry_mir::Intrinsic,
        mut args: impl Iterator<Item = &'e Expr>,
    ) -> Option<Provenance> {
        use perry_mir::Intrinsic::*;
        let reader = site.owner;
        let base = args.next()?;
        let source = self.input_at(site, base);
        let object = source.origin;
        Some(match op {
            // Views can share bytes while owning different properties.
            TypedArrayBytes | BytesFillRandom => object,
            op if op.returns_typed_array() => self.facts.allocation(site),
            WeakRefNew => {
                let reference = self.facts.allocation(site);
                self.store(reader, reference, Selector::WeakTarget, source);
                reference
            }
            WeakRefDeref => self.load(site, object, Selector::WeakTarget),
            JsonArrayPush => {
                let item = self.spread_element(site, args.next()?);
                self.mutate(reader, source, Member(Data, Property::Element), item);
                Provenance::EMPTY
            }
            JsonSetIntegrity => {
                self.mutate(reader, source, Selector::Integrity, Value::scalar(Ty::VOID));
                Provenance::EMPTY
            }
            JsonToObject => self.object_coercion(site, object),
            JsonCreate | JsonCreateWith => {
                let fresh = self.facts.allocation(site);
                self.store(site.owner, fresh, Selector::Prototype, source);
                if op == JsonCreateWith {
                    self.copy_fields(
                        reader,
                        index,
                        fresh,
                        self.input_at(site, args.next()?),
                        CopyMode::Define,
                    );
                }
                fresh
            }
            JsonSetPrototype | JsonReflectSetPrototype => {
                self.mutate(
                    site.owner,
                    source,
                    Selector::Prototype,
                    self.input_at(site, args.next()?),
                );
                if op == JsonReflectSetPrototype {
                    Provenance::EMPTY
                } else {
                    object
                }
            }
            JsonGetPrototype => self.load(site, object, Selector::Prototype),
            JsonAccessor => self.load(site, object, Selector::Accessor),
            JsonDescriptor
            | JsonPropertyWrite
            | JsonOwnData
            | JsonPropertyRead
            | JsonReflectDelete
            | JsonDefineProperty
            | JsonReflectDefineProperty => {
                let k = self.property_key(
                    site,
                    source.ty,
                    hir_compat::MemberKey::computed(args.next()?, 0),
                )?;
                if op == JsonOwnData {
                    return Some(self.load(site, object, Selector::Own(Data, k)));
                }
                if op == JsonDescriptor {
                    let parts = self
                        .inspect_properties(reader, object, Inventory::Own)
                        .parts(k);
                    return Some(
                        self.literal_descriptor(site, object, parts, |part| Selector::Own(part, k)),
                    );
                }
                if matches!(op, JsonPropertyRead | JsonPropertyWrite) {
                    let slot = self.facts.allocation(site);
                    let read = op == JsonPropertyRead;
                    let method = if read {
                        Member(Getter, k)
                    } else {
                        Member(Setter, k)
                    };
                    let function = self.load(site, object, method);
                    self.store(
                        site.owner,
                        slot,
                        Selector::Accessor,
                        Value::dynamic(function),
                    );
                    if read {
                        let value = self.load(site, object, Member(Data, k));
                        return Some(self.facts.origins.join(slot, value));
                    }
                    self.mutate(
                        site.owner,
                        source,
                        Member(Data, k),
                        self.input_at(site, args.next()?),
                    );
                    return Some(slot);
                }

                if op == JsonReflectDelete {
                    self.remove_member(site.owner, source, k);
                    return Some(Provenance::EMPTY);
                }
                if op == JsonReflectDefineProperty
                    && self.runs_natively(site.owner)
                    && self.affects_array(k)
                {
                    self.sparse_array(site.owner, source.origin);
                }
                self.define(site, source, k, self.input_at(site, args.next()?));
                if op == JsonDefineProperty {
                    object
                } else {
                    Provenance::EMPTY
                }
            }
            JsonSpreadProperties => {
                self.copy_fields(
                    reader,
                    index,
                    object,
                    self.input_at(site, args.next()?),
                    CopyMode::Spread(&[]),
                );
                Provenance::EMPTY
            }
            JsonDefineProperties => {
                self.copy_fields(
                    reader,
                    index,
                    object,
                    self.input_at(site, args.next()?),
                    CopyMode::Define,
                );
                object
            }
            JsonDescriptors => {
                let fresh = self.facts.allocation(site);
                self.copy_fields(reader, index, fresh, source, CopyMode::Describe);
                fresh
            }
            JsonPromiseOrigin => object,
            JsonPromiseValue => self.load(site, object, Selector::Fulfilled),
            JsonIterBegin => self.load(site, object, Selector::Iterated),
            JsonNewError => {
                let error = self.facts.allocation(site);
                self.adopt_cause(site, error, self.input_at(site, args.next()?));
                error
            }
            ExceptionView => object,
            ExceptionCause => self.load_field(site, object, "cause"),
            SuppressedError => self.load_field(site, object, "error"),
            SuppressedPrior => self.load_field(site, object, "suppressed"),
            JsonCollectionIterNext => {
                let value = self.load(site, object, Member(Data, Property::Element));
                self.iteration_result(site, Value::dynamic(value))
            }
            NewCollectionEntry | CollectionSlot => Provenance::EMPTY,
            _ => return None,
        })
    }

    fn expression_origin(
        &mut self,
        site: Site,
        index: ExprIdx,
        expr: &'h Expr,
        ty: Ty,
    ) -> Provenance {
        let reader = site.owner;
        if hir_compat::global_receiver(expr) {
            return self.facts.input(reader, Port::Global);
        }
        if let Some((object, _, field, access)) = hir_compat::static_slot(expr)
            && self.index.expressions.static_field(object).is_some()
            && let Some(class) = self.referenced_class(object)
        {
            let base = Value::dynamic(self.class_origin(reader, class, ClassHome::Constructor));
            let key = self.static_key(class, hir_compat::FieldKey::named(field));
            return self.member_effect(site, base, key, access, ty);
        }
        if let Some(reference) = hir_compat::Reference::of(expr)
            && reference.writes()
        {
            let base = self.input_at(site, reference.object);
            if let hir_compat::MemberKey::Computed(expr, _) = reference.key
                && let TyKind::Union(arms) = self.types.kind(self.input_at(site, expr).ty)
                && let Some(keys) = self
                    .types
                    .items(arms)
                    .map(|id| Value::pending(self.types[id]).computed_key(self.types, self.ctx))
                    .collect::<Option<Vec<_>>>()
            {
                let mut result = Provenance::Pending;
                for key in keys {
                    let output = self.member_effect(site, base, key, reference.access, ty);
                    result = self.facts.origins.join(result, output);
                }
                return result;
            }
            let Some(key) = self.property_key(site, base.ty, reference.key) else {
                return Provenance::Pending;
            };
            return self.member_effect(site, base, key, reference.access, ty);
        }
        if let Expr::Call { callee, args, .. } = expr
            && let Some(call) = hir_compat::runtime_call(callee, args)
        {
            use hir_compat::RuntimeCall::*;
            use perry_mir::Intrinsic as Op;
            match call {
                Literal(hir_compat::LiteralOp::Accessor, [object, key, get, set]) => {
                    let base = self.input_at(site, object);
                    let Some(k) = self.property_key(
                        site,
                        Ty::DYNAMIC,
                        hir_compat::MemberKey::computed(key, 0),
                    ) else {
                        return Provenance::Pending;
                    };
                    for (slot, expr) in [(Member(Getter, k), get), (Member(Setter, k), set)] {
                        if !matches!(expr, Expr::Undefined) {
                            self.store(reader, base.origin, slot, self.input_at(site, expr));
                        }
                    }
                    return Provenance::EMPTY;
                }
                Literal(hir_compat::LiteralOp::Data, [object, key, value]) => {
                    let base = self.input_at(site, object);
                    let Some(key) = self.property_key(
                        site,
                        Ty::DYNAMIC,
                        hir_compat::MemberKey::computed(key, 0),
                    ) else {
                        return Provenance::Pending;
                    };
                    self.store(
                        reader,
                        base.origin,
                        Member(Data, key),
                        self.input_at(site, value),
                    );
                    return Provenance::EMPTY;
                }
                Literal(
                    op @ (hir_compat::LiteralOp::Spread | hir_compat::LiteralOp::Prototype),
                    operands,
                ) => {
                    let op = if op == hir_compat::LiteralOp::Spread {
                        Op::JsonSpreadProperties
                    } else {
                        Op::JsonSetPrototype
                    };
                    self.intrinsic_origin(site, index, op, operands.iter());
                    return Provenance::EMPTY;
                }
                CopyArraySlots(first, rest) => {
                    let dest = self.facts.allocation(site);
                    for item in std::iter::once(first).chain(rest) {
                        if self.has_property(reader, self.input_at(site, item).origin, Probe::Holes)
                        {
                            self.record_holes(reader, dest);
                        }
                        let value = self.spread_element(site, item);
                        self.store(reader, dest, Member(Data, Property::Element), value);
                    }
                    return dest;
                }
                Iterator(source, view) => {
                    let iterator = self.facts.builtin(reader, index, view.home());
                    let source = self.input_at(site, source);
                    if matches!(view, perry_mir::iteration::IteratorView::Array(_)) {
                        self.store(
                            reader,
                            iterator,
                            Selector::Iterated,
                            Value::dynamic(source.origin),
                        );
                    }
                    let item = self.iterator_item(site, source, Some(view));
                    self.store(
                        reader,
                        iterator,
                        Member(Data, Property::Element),
                        Value::dynamic(item),
                    );
                    return iterator;
                }
                MapStorage(rows) => {
                    let dest = self.facts.allocation(site);
                    let row = self.load(
                        site,
                        self.input_at(site, rows).origin,
                        Member(Data, Property::Element),
                    );
                    for (i, key) in Selector::COLLECTION.into_iter().enumerate() {
                        let origin = self.load(site, row, Member(Data, Property::item(i)));
                        self.store(reader, dest, key, Value::dynamic(origin));
                    }
                    return dest;
                }
                Intrinsic(Op::JsonBind, [function, args, ..]) => {
                    let bound = self
                        .facts
                        .allocation(Site::new(reader, Operation::Bound(index)));
                    let function = self.input_at(site, function).origin;
                    let args = self.input_at(site, args).origin;
                    let receiver = self.load(site, args, Member(Data, Property::Item(0)));
                    let prefix = self.load(site, args, Member(Data, Property::Element));
                    for (key, source) in [
                        (Selector::BoundTarget, function),
                        (Selector::This, receiver),
                        (Selector::Prefix, prefix),
                    ] {
                        let prior = self.load(site, function, key);
                        let value = self.facts.origins.join(prior, source);
                        self.store(reader, bound, key, Value::dynamic(value));
                    }
                    return bound;
                }
                Intrinsic(op, operands) => {
                    if let Some(result) = self.intrinsic_origin(site, index, op, operands.iter()) {
                        return result;
                    }
                }
                _ => {}
            }
        } else if let Some((op, inputs)) = builtins::hir_intrinsic(expr, false) {
            let args = inputs.map_while(|input| match input {
                builtins::IntrinsicInput::Dynamic(operand) => operand,
                _ => None,
            });
            if let Some(result) = self.intrinsic_origin(site, index, op.kind(), args) {
                return result;
            }
        }
        if ty == Ty::BOTTOM {
            return Provenance::Pending;
        }
        if !self.types.may_reference(ty) {
            if let Expr::LocalGet(id) = expr {
                if let Some(local) = self.index.local_idx(*id)
                    && self.index.locals.rows[local].owner == self.instances[reader].template
                    && self.index.locals.rows[local].rebinding != Rebinding::External
                    && let Some(loc) = self.local_location(reader, local)
                    && let origin @ (Provenance::Field(..) | Provenance::Parameter(_)) =
                        self.subscribed_value(reader, loc).0.origin
                {
                    return origin;
                }
                return Provenance::EMPTY;
            }
            if let Some((object, hir_compat::MemberKey::Named(name, _))) = hir_compat::member(expr)
            {
                let base = self.input_at(site, object);
                if let Some(class) = self.types.class_of(base.ty)
                    && self
                        .index
                        .class(self.class_insts[class].class)
                        .direct_constructor
                    && self.instance_field(class, name).is_some()
                {
                    return Provenance::field(base.origin, self.types.intern_name(name));
                }
            }
            return Provenance::EMPTY;
        }
        if let Some(record) = self.index.locals.expression(expr) {
            use hir_compat::RecordExpr::*;
            return match record {
                Payload(_, value) => {
                    let source = self.input_at(site, value).origin;
                    self.implicit_next(reader, source, self.iterator_key);
                    source
                }
                Value(value) | RequireObject(value) | RestAppend(value, _) => {
                    self.input_at(site, value).origin
                }
                _ => Provenance::EMPTY,
            };
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            let base = self.input_at(site, object);
            if key.iterated() && !self.type_may_be_array(base.ty) {
                return self.iterator_item(site, base, None);
            }
            let Some(key) = self.property_key(site, base.ty, key) else {
                return Provenance::Pending;
            };
            return self.property_access(site, base.origin, base, key, PropertyOp::Get);
        }
        if let Some(fields) = self.index.expressions.object_fields(expr) {
            self.facts.origins.literals.insert(index.index());
            let origin = self.facts.allocation(site);
            for (name, value) in fields {
                let key = Member(Data, Property::Field(self.types.intern_name(name)));
                self.store(reader, origin, key, self.input_at(site, value));
            }
            return origin;
        }
        match expr {
            Expr::ObjectAssign { target, sources } => {
                let target = self.object_coercion(site, self.input_at(site, target).origin);
                for source in sources {
                    let source = self.input_at(site, source);
                    self.note_assignment(reader, source);
                    self.copy_fields(reader, index, target, source, CopyMode::Assign);
                }
                target
            }
            Expr::LocalGet(id) => self.local_origin(site, *id),
            Expr::ClassEnvGet { index, .. } | Expr::ClassCaptureValue { index, .. } => {
                match self.referenced_class(expr) {
                    Some(class) => {
                        let (environment, slot) = self.captured_slot(reader, class, *index);
                        let origin = self.load(site, environment, slot);
                        let variable = self.captured_variable(class, *index);
                        let held = self.subscribed_value(reader, variable).0.origin;
                        self.denote(origin, held);
                        origin
                    }
                    None => Provenance::UNKNOWN,
                }
            }
            Expr::This => self.receiver_origin(reader),
            Expr::Conditional {
                then_expr: a,
                else_expr: b,
                ..
            }
            | Expr::Logical {
                left: a, right: b, ..
            } => self
                .facts
                .origins
                .join(self.input_at(site, a).origin, self.input_at(site, b).origin),
            Expr::LocalSet(_, body)
            | Expr::ScopedTemp { body, .. }
            | Expr::PrivateGuard { object: body, .. }
            | Expr::ClassEnvSet { value: body, .. }
            | Expr::ObjectSeal(body)
            | Expr::ObjectPreventExtensions(body) => self.input_at(site, body).origin,
            Expr::ObjectFreeze(body) => {
                let base = self.input_at(site, body).origin;
                self.store(reader, base, Selector::Integrity, Value::scalar(Ty::VOID));
                base
            }
            Expr::Sequence(parts) => {
                if let Some(items) = hir_compat::const_tuple(parts) {
                    let base = self.facts.allocation(site);
                    self.stored_items(site, base, items, true);
                    base
                } else {
                    parts
                        .last()
                        .map_or(Provenance::EMPTY, |last| self.input_at(site, last).origin)
                }
            }
            Expr::Array(items, _) => {
                let base = self.facts.allocation(site);
                self.stored_items(
                    site,
                    base,
                    items,
                    matches!(self.types.layout(ty), Some(Layout::Tuple(_))),
                );
                base
            }
            Expr::ArraySpread(items) => {
                use perry_hir::ir::ArrayElement;
                let base = self.facts.allocation(site);
                for item in items {
                    let value = match item {
                        ArrayElement::Expr(e) => self.input_at(site, e),
                        ArrayElement::Hole => {
                            self.record_holes(reader, base);
                            continue;
                        }
                        ArrayElement::Spread(e) => self.spread_element(site, e),
                    };
                    self.store(reader, base, Member(Data, Property::Element), value);
                }
                base
            }
            Expr::ObjectSpread { parts } => {
                let base = self.facts.allocation(site);
                for part in parts {
                    let value = self.input_at(site, part.value());
                    if let Some(name) = hir_compat::static_property(part) {
                        let key = Member(Data, Property::Field(self.types.intern_name(name)));
                        self.store(reader, base, key, value);
                    } else if let perry_hir::ir::ObjectPart::Computed { key, .. } = part {
                        let Some(key) =
                            self.property_key(site, ty, hir_compat::MemberKey::computed(key, 0))
                        else {
                            continue;
                        };
                        self.store(reader, base, Member(Data, key), value);
                    } else {
                        self.copy_fields(reader, index, base, value, CopyMode::Spread(&[]));
                    }
                }
                base
            }
            Expr::ObjectRest {
                object,
                exclude_keys,
                ..
            } => {
                let base = self.facts.allocation(site);
                self.copy_fields(
                    reader,
                    index,
                    base,
                    self.input_at(site, object),
                    CopyMode::Spread(exclude_keys),
                );
                base
            }
            Expr::New { args, .. } if matches!(self.types.layout(ty), Some(Layout::Array(_))) => {
                let base = self.facts.allocation(site);
                if matches!(args.as_slice(), [item] if matches!(self.types.widened(self.input_at(site,item).ty), Ty::NUMBER | Ty::INT32))
                {
                    self.record_holes(reader, base);
                } else {
                    self.stored_items(site, base, args, false);
                }
                base
            }
            Expr::ErrorNewWithCause { cause, .. } => {
                let error = self.facts.allocation(site);
                self.store_field(site, error, "cause", self.input_at(site, cause));
                error
            }
            Expr::ErrorNewWithOptions { options, .. } => {
                let error = self.facts.allocation(site);
                self.adopt_cause(site, error, self.input_at(site, options));
                error
            }
            Expr::New {
                class_name, args, ..
            } if class_name == "SuppressedError"
                && self.types.kind(ty).home() == Some(Home::ErrorPrototype) =>
            {
                let error = self.facts.allocation(site);
                for (name, value) in ["error", "suppressed"].into_iter().zip(args) {
                    self.store_field(site, error, name, self.input_at(site, value));
                }
                error
            }
            Expr::Object(_) | Expr::New { .. } => self.facts.allocation(site),
            expr if let Some([source]) = hir_compat::clone_arguments(expr) => {
                let base = self.facts.allocation(site);
                let source = self.input_at(site, source);
                if self.array_annotation(source.ty) {
                    let items = Member(Data, Property::Element);
                    let origin = self.load(site, source.origin, items);
                    let ty = Ty::BOTTOM;
                    self.store(reader, base, items, Value { ty, origin });
                } else {
                    self.copy_fields(reader, index, base, source, CopyMode::Spread(&[]));
                }
                base
            }
            Expr::JsonParse(_) if ty == Ty::DYNAMIC => self.facts.allocation(site),
            _ => Provenance::UNKNOWN,
        }
    }
}
