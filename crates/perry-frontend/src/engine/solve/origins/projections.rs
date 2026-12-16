//! Reads follow explicit prototype links. Copies and writes use only the receiver's slots.
use super::*;

impl Write {
    fn overlaps(self, base: OriginId, field: Property, types: &TypeTable) -> bool {
        matches!(self, Self::Property(target, key) if (target.is_none() || target == Some(base))
            && key.overlaps(field, types))
    }
}

impl Solver<'_, '_> {
    pub(in crate::engine::solve) fn project(
        &mut self,
        owner: InstanceId,
        expr: &Expr,
        bases: Provenance,
        key: Selector,
    ) -> Provenance {
        let Some(index) = self.index.expressions.index(expr) else {
            return Provenance::UNKNOWN;
        };
        self.load(Site::new(owner, Operation::Expression(index)), bases, key)
    }

    fn lookup_chain(&mut self, reader: InstanceId, bases: Provenance) -> Provenance {
        if let Some(chain) = self
            .facts
            .read_cache(reader)
            .shapes
            .get(&bases)
            .and_then(|s| s.chain)
        {
            return chain;
        }
        let origins = &self.facts.origins;
        let mut parents = Vec::new();
        let mut next = 0;
        let mut current = bases;
        loop {
            for target in origins.targets(reader, current) {
                let (_, values) = self.facts.origins.projections(
                    &self.facts.values,
                    self.types,
                    &mut self.facts.subscriptions,
                    reader,
                    target,
                    Selector::Prototype,
                );
                for (_, parent) in values {
                    if parent.origin != bases && !parents.contains(&parent.origin) {
                        parents.push(parent.origin);
                    }
                }
            }
            let Some(&prototype) = parents.get(next) else {
                break;
            };
            current = prototype;
            next += 1;
        }
        let chain = if parents.is_empty() {
            bases
        } else {
            parents.push(bases);
            self.facts.origins.union(&parents)
        };
        self.facts.cache.shapes.entry(bases).or_default().chain = Some(chain);
        chain
    }

    pub(super) fn load(&mut self, site: Site, bases: Provenance, key: Selector) -> Provenance {
        let reader = site.owner;
        let (data, bases) = match self.facts.read_cache(reader).projections.get(&(bases, key)) {
            Some(&read) => read,
            None => {
                let read = self.read_projection(reader, bases, key);
                self.facts.cache.projections.insert((bases, key), read);
                read
            }
        };
        if bases == Provenance::Pending {
            return data;
        }
        let site = if let Members::One(id) = bases.members() {
            match self.facts.origins.objects[id].name {
                // A single property copy can call several getters.
                Origin::Invoke(call) => Site::new(reader, Operation::Invocation(call)),
                // Repeated reads share the binding until substitution supplies its call context.
                Origin::Input(_, Port::Binding(local)) => {
                    Site::new(reader, Operation::Binding(local))
                }
                Origin::Load(source, Selector::Capture(local), _)
                    if source == Site::new(reader, Operation::Binding(local)) =>
                {
                    source
                }
                _ => site,
            }
        } else {
            site
        };
        let load = self.facts.intern(Origin::Load(site, key, bases));
        self.facts.origins.join(data, Provenance::one(load))
    }

    fn read_projection(
        &mut self,
        reader: InstanceId,
        bases: Provenance,
        key: Selector,
    ) -> (Provenance, Provenance) {
        let bases = if matches!(key, Member(..)) {
            self.lookup_chain(reader, bases)
        } else {
            bases
        };
        if matches!(key, Selector::Enumerated(..))
            && let Some(missing) = self.facts.cache.shapes.get(&bases).and_then(|s| s.missing)
        {
            return missing;
        }
        let mut sources = Vec::new();
        let mut pending = Vec::new();
        let mut fields = FxHashMap::<_, Vec<Provenance>>::default();
        // Only a caller can supply a deferred projection. The module has none.
        let defer = self.facts.origins.module != Some(reader);
        if bases.is_open() {
            sources.push(Provenance::UNKNOWN);
        }
        for target in self.facts.origins.targets(reader, bases) {
            let (delivery, rows) = self.facts.origins.projections(
                &self.facts.values,
                self.types,
                &mut self.facts.subscriptions,
                reader,
                target,
                key,
            );
            for (field, value) in rows {
                if let Selector::Enumerated(part, name) = field {
                    fields.entry(field).or_default().push(value.origin);
                    // A symbolic key also contributes to the caller's unknown keys.
                    if matches!(name, Property::Argument(_)) {
                        fields
                            .entry(Selector::Enumerated(part, Property::Any))
                            .or_default()
                            .push(value.origin);
                    }
                } else {
                    sources.push(value.origin);
                }
            }
            // A caller can send a value into a frame allocated in this body.
            if defer
                && let Target::Named(id) = target
                && (key == Selector::Sent
                    || match self.facts.origins.objects[id].name {
                        Origin::Alloc(_) => match key {
                            Selector::Capture(local) => {
                                self.index.locals.rows[local].rebinding == Rebinding::External
                            }
                            Member(..)
                            | Selector::Own(..)
                            | Selector::Enumerated(..)
                            | Selector::Prototype
                            | Selector::CollectionKey
                            | Selector::CollectionValue => delivery != Delivery::Never,
                            _ => false,
                        },
                        Origin::Invoke(call) => {
                            let loc = self.facts.origins.calls[call].deferred;
                            self.facts.subscriptions.read(reader, Fact::Storage(loc));
                            self.facts.values[loc].origin.members() != Members::Empty
                        }
                        _ => true,
                    })
            {
                pending.push(Provenance::one(id));
            }
        }
        let later = self.facts.origins.union(&pending);
        if matches!(key, Selector::Enumerated(..)) {
            // Enumeration reads the whole shape once, including absence and residual writes.
            let missing = (self.facts.origins.union(&sources), later);
            self.facts.cache.shapes.entry(bases).or_default().missing = Some(missing);
            let mut selected = missing;
            for (name, mut values) in fields {
                values.extend_from_slice(&sources);
                let read = (self.facts.origins.union(&values), later);
                if name == key {
                    selected = read;
                } else {
                    self.facts.cache.projections.insert((bases, name), read);
                }
            }
            return selected;
        }
        if let Member(..) = key {
            self.inherited_methods(reader, bases, key, |solver, arm| {
                sources.push(solver.facts.input(reader, Port::Function(arm)));
            });
        }
        (self.facts.origins.union(&sources), later)
    }

    pub(super) fn class_origin(
        &mut self,
        reader: InstanceId,
        class: ClassId,
        home: ClassHome,
    ) -> Provenance {
        let base = self.facts.input(reader, Port::Class(class, home));
        let mut current = base;
        for parent in self.index.ancestry(class).skip(1) {
            let next = self.facts.input(reader, Port::Class(parent, home));
            self.store(reader, current, Selector::Prototype, Value::dynamic(next));
            current = next;
        }
        base
    }

    pub(super) fn static_key(&mut self, class: ClassId, key: hir_compat::FieldKey<'_>) -> Property {
        use hir_compat::FieldKey::*;
        match key {
            Public(name) | Capture(name) => Property::Field(self.types.intern_name(name)),
            Private(name) => Property::Field(
                self.types
                    .intern_name(&perry_hir::private_names::private_value_key(class.0, name)),
            ),
            Computed(_) => Property::Index,
        }
    }

    fn origin_class(&self, base: OriginId) -> Option<(ClassId, ClassHome)> {
        Some(match self.facts.origins.objects[base].name {
            Origin::Input(_, Port::Class(id, home)) => (id, home),
            Origin::Alloc(_) => match self.allocation_site(base)? {
                SiteResolution::ClassValue(id, _) => {
                    (self.class_insts[id].class, ClassHome::Constructor)
                }
                SiteResolution::ClassNew(id) => (self.class_insts[id].class, ClassHome::Prototype),
                _ => return None,
            },
            _ => return None,
        })
    }

    pub(super) fn inspect_properties(
        &mut self,
        reader: InstanceId,
        bases: Provenance,
        inventory: Inventory,
    ) -> PropertySpan {
        let key = bases;
        if let Some(properties) = *self
            .facts
            .read_cache(reader)
            .shapes
            .entry(key)
            .or_default()
            .inventory(inventory)
        {
            return properties;
        }
        let mut properties = PropertySet::default();
        let own = inventory == Inventory::Own;
        let bases = if own {
            if bases.is_open() {
                properties.insert((Data, Property::Any));
            }
            bases
        } else {
            self.lookup_chain(reader, bases)
        };
        self.for_origins(bases, |solver, base| {
            let delivery = solver.facts.subscriptions.read(reader, Fact::Origin(base));
            let object = &solver.facts.origins.objects[base];
            let rows = object.slots;
            if object.accepts_caller_properties(delivery) {
                let slot = solver
                    .facts
                    .slot(Target::Named(base), Selector::Inspect(inventory));
                solver.facts.subscriptions.read(reader, Fact::Storage(slot));
                if let Some(keys) = solver.facts.origins.candidates.get(&slot) {
                    properties.extend(keys.iter().copied());
                }
            }
            for (key, _) in solver.facts.origins.entries(rows) {
                if let Member(part, k) = key
                    && (own || part != Data)
                {
                    properties.insert((part, k));
                }
            }
            if !own {
                solver.class_properties(base, |_, part, k, _| {
                    if part != Data {
                        properties.insert((part, k));
                    }
                });
            }
        });
        let properties = self.observations.properties.extend(properties);
        *self
            .facts
            .cache
            .shapes
            .entry(key)
            .or_default()
            .inventory(inventory) = Some(properties);
        properties
    }

    fn class_properties(
        &mut self,
        base: OriginId,
        mut visit: impl FnMut(&mut Self, Part, Property, TemplateId),
    ) {
        let Some((class, home)) = self.origin_class(base) else {
            return;
        };
        let index = self.index;
        for cls in index.ancestry(class) {
            for &(member, template) in &index.class(cls).members {
                if member.home != home || member.private() {
                    continue;
                }
                let part = match member.kind {
                    MemberKind::Method => Data,
                    MemberKind::Getter => Getter,
                    MemberKind::Setter => Setter,
                };
                let k = Property::Field(self.types.intern_name(member.name));
                if cls == class
                    || index
                        .class_members(class, home, member.name)
                        .any(|(_, t)| t == template)
                {
                    visit(self, part, k, template);
                }
            }
        }
    }

    fn inherited_methods(
        &mut self,
        reader: InstanceId,
        objects: Provenance,
        key: Selector,
        mut visit: impl FnMut(&mut Self, BoxedId),
    ) {
        let mut homes = Homes::default();
        self.for_origins(objects, |solver, base| {
            solver.class_properties(base, |solver, part, k, template| {
                if key.overlaps(Member(part, k), solver.types) {
                    solver
                        .facts
                        .subscriptions
                        .read(reader, Fact::Flag(Flag::Dynamic(template)));
                    if let Some(arm) = solver.template_uses[template].arm {
                        visit(solver, arm);
                    }
                }
            });
            if !matches!(key, Member(Data, _)) {
                return;
            }
            let chain = match solver.facts.origins.objects[base].name {
                Origin::Input(_, Port::Function(code)) => solver
                    .builtin_row(code)
                    .filter(|row| row.home == Home::Global)
                    .map_or(&[][..], |row| Home::statics(row.key.name())),
                Origin::Alloc(Site {
                    operation: Operation::Builtin(home, _),
                    ..
                }) => home.chain(),
                _ => return,
            };
            homes.insert(Homes::of(chain));
        });
        if homes == Homes::default() {
            return;
        }
        for (template, row) in self.index.builtins() {
            if row.data().is_some() {
                continue;
            }
            for (home, member) in row.properties() {
                if !homes.intersects(Homes::of(&[home])) {
                    continue;
                }
                let selector = match member {
                    BuiltinKey::Name(name) => {
                        Member(Data, Property::Field(self.types.intern_name(name)))
                    }
                    BuiltinKey::Symbol(name) => {
                        Member(Data, self.symbol_key(&Expr::WellKnownSymbol(name)))
                    }
                    _ => continue,
                };
                if !key.overlaps(selector, self.types) {
                    continue;
                }
                self.facts.flags.homes.insert(Homes::of(home.chain()));
                self.facts
                    .subscriptions
                    .read(reader, Fact::Flag(Flag::Dynamic(template)));
                if let Some(arm) = self.template_uses[template].arm {
                    visit(self, arm);
                }
            }
        }
    }

    fn symbol_key(&mut self, expr: &Expr) -> Property {
        Property::Symbol(
            expr.known_symbol()
                .map(|name| self.types.intern_name(&name)),
        )
    }

    pub(super) fn property_key(
        &mut self,
        site: Site,
        receiver: Ty,
        key: hir_compat::MemberKey<'_>,
    ) -> Property {
        if let hir_compat::MemberKey::Computed(expr, _) = key {
            if matches!(expr, Expr::WellKnownSymbol(_) | Expr::SymbolFor(_)) {
                return self.symbol_key(expr);
            }
            let value = self.input_at(site, expr);
            if let Provenance::Parameter(i) = value.origin
                && value.ty == Ty::STRING
            {
                return Property::Argument(i);
            }
            let ty = value.ty;
            if ty == Ty::SYMBOL {
                return Property::Symbol(None);
            }
            if let activation::Key::Name(name) = self.key(ty) {
                return Property::Field(self.types.intern_name(name.get(self.ctx)));
            }
        }
        let ty = self.types.strip_nullish(receiver).0;
        let kind = self.types.kind(ty);
        if matches!(kind, TyKind::Object { index: Some(_), .. }) {
            return Property::Index;
        }
        let position = match key {
            hir_compat::MemberKey::Named(name, _) => {
                perry_mir::array_index(name.as_bytes()).map(|i| i as usize)
            }
            hir_compat::MemberKey::Computed(expr, _) => hir_compat::tuple_position(expr),
        };
        if let Some(i) = position {
            return match kind {
                TyKind::Array(_) | TyKind::Cell { .. } => Property::Element,
                TyKind::ClassInst(_) | TyKind::Object { .. } => {
                    Property::Field(self.types.intern_name(&i.to_string()))
                }
                _ => Property::Item(i),
            };
        }
        match key {
            hir_compat::MemberKey::Named(name, _) => Property::Field(self.types.intern_name(name)),
            hir_compat::MemberKey::Computed(expr, _)
                if self.is_index(self.input_at(site, expr).ty) =>
            {
                Property::Element
            }
            hir_compat::MemberKey::Computed(..)
                if matches!(kind, TyKind::Object { .. } | TyKind::ClassInst(_)) =>
            {
                Property::Index
            }
            hir_compat::MemberKey::Computed(..) => Property::Any,
        }
    }

    pub(in crate::engine::solve) fn has_property(
        &mut self,
        reader: InstanceId,
        objects: Provenance,
        probe: Probe,
    ) -> bool {
        // A field read needs proof of absence. An implicit call only needs
        // substitution when a known method can contribute a reference.
        let (key, opaque) = match probe {
            Probe::Call(probe) => {
                let mut possible = probe == CallProbe::Opaque
                    && (objects.is_open() || objects == Provenance::EMPTY);
                self.for_origins(objects, |solver, id| {
                    possible = possible || solver.call_target(reader, id, probe)
                });
                return possible;
            }
            Probe::Field(name) => (Member(Data, Property::Field(name)), true),
            Probe::Iterator => (
                Member(Data, self.symbol_key(&Expr::WellKnownSymbol("iterator"))),
                false,
            ),
            Probe::Holes => (Selector::Absent(Property::Element), true),
        };
        let objects = if probe == Probe::Holes {
            objects
        } else {
            self.lookup_chain(reader, objects)
        };
        let mut present = opaque && (objects.is_open() || objects == Provenance::EMPTY);
        self.for_origins(objects, |solver, base| {
            if present {
                return;
            }
            let object = &solver.facts.origins.objects[base];
            let delivery = solver.facts.subscriptions.read(reader, Fact::Origin(base));
            present = opaque && object.visibility.exposed()
                || solver
                    .facts
                    .origins
                    .entries(object.slots)
                    .any(|(candidate, _)| match (key, candidate) {
                        (Selector::Absent(k), Selector::Absent(other)) => {
                            k.overlaps(other, solver.types)
                        }
                        (Member(..), Member(_, k)) => {
                            key.overlaps(Member(Data, k), solver.types)
                                && (opaque || k != Property::Any)
                        }
                        _ => false,
                    });
            if !present && object.accepts_caller_properties(delivery) {
                let slot = solver
                    .facts
                    .slot(Target::Named(base), Selector::Lookup(probe));
                present = solver.facts.read_storage(reader, slot).1 != Ty::BOTTOM;
            }
        });
        if !present && probe != Probe::Holes {
            self.inherited_methods(reader, objects, key, |_, _| present = true);
        }
        present
    }

    pub(super) fn field_layout(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        key: Selector,
        initial: Ty,
    ) -> Ty {
        self.facts.subscriptions.read(reader, Fact::Origin(base));
        self.facts
            .origins
            .entries(self.facts.origins.objects[base].slots)
            .fold(initial, |layout, (field, slot)| {
                if field == Member(Data, Property::Any) || !key.overlaps(field, self.types) {
                    return layout;
                }
                self.facts.subscriptions.read(reader, Fact::Storage(slot));
                let value = self.facts.values[slot];
                if Selector::COLLECTION.contains(&key)
                    && self.types.may_reference(layout)
                    && !self.types.same_shape(layout, value.ty, true)
                {
                    Ty::DYNAMIC
                } else {
                    self.types.field_storage(layout, value.ty)
                }
            })
    }

    pub(in crate::engine::solve) fn projected_fields<'a>(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        fields: impl IntoIterator<Item = (Selector, &'a mut Ty)>,
    ) -> Provenance {
        let Some(index) = self.index.expressions.index(expr) else {
            return Provenance::EMPTY;
        };
        let bases = self.at_expression(reader, index, expr, |solver, site| {
            solver.facts.allocation(site)
        });
        for (key, ty) in fields {
            self.for_origins(bases, |solver, base| {
                *ty = solver.field_layout(reader, base, key, *ty);
            });
        }
        bases
    }

    // A record's physical layout need not include later own properties.
    pub(in crate::engine::solve) fn copy_shape(
        &mut self,
        reader: InstanceId,
        source: &Expr,
        ty: Ty,
    ) -> Option<Vec<ObjectProp>> {
        let fields = self.object_props_of(ty)?;
        let keys = self.inspect_properties(reader, self.operand(source).origin, Inventory::Own);
        let closed = self.observations.properties[keys].iter().all(|&(part, k)| {
            part == Data
                && matches!(k,Property::Field(field) if fields.iter().any(|p|p.name==field))
        });
        closed.then_some(fields)
    }

    pub(in crate::engine::solve) fn closed_object(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        mut props: Vec<ObjectProp>,
    ) -> Ty {
        let bases = self.projected_fields(
            reader,
            expr,
            props
                .iter_mut()
                .map(|field| (Member(Data, Property::Field(field.name)), &mut field.ty)),
        );
        if !props.is_empty() {
            let origins = &self.facts.origins;
            if origins
                .ids(bases)
                .any(|base| origins.reconfigured.contains(base.index()))
                || origins
                    .ids(bases)
                    .any(|base| origins.objects[base].visibility.exposed())
                    && std::iter::once(None)
                        .chain(props.iter().map(|p| Some(p.name)))
                        .any(|key| {
                            self.facts
                                .subscriptions
                                .read(reader, Fact::EscapedAccessor(key));
                            origins.escaped_accessors.contains(&key)
                        })
            {
                for field in props {
                    self.make_dynamic(field.ty);
                }
                return Ty::DYNAMIC;
            }
        }
        self.types.object(&props, None)
    }

    pub(in crate::engine::solve) fn overwrites_path<'s>(
        &mut self,
        reader: InstanceId,
        root: LocalId,
        fields: impl Iterator<Item = &'s str>,
        write: Write,
    ) -> bool {
        let Some(local) = self.index.local_idx(root) else {
            return true;
        };
        if self.index.locals.rows[local].owner != self.instances[reader].template {
            return true;
        }
        let Some(loc) = self.local_location(reader, local) else {
            return true;
        };
        let mut path = self.subscribed_value(reader, loc).0.origin;
        for name in fields {
            let Provenance::Known(Members::One(base)) = path else {
                return true;
            };
            let field = Property::Field(self.types.intern_name(name));
            if write.overlaps(base, field, self.types)
                || name == "length" && write.overlaps(base, Property::Element, self.types)
            {
                return true;
            }
            let Some(slot) = self.own_data_slot(reader, base, field) else {
                return true;
            };
            let (value, delivery) = self.subscribed_value(reader, slot);
            if write == Write::Reentry
                && (!matches!(
                    self.facts.origins.objects[base].name,
                    Origin::Alloc(Site {
                        context: None,
                        operation: Operation::Expression(_),
                        ..
                    })
                ) || delivery != Delivery::Never)
            {
                return true;
            }
            path = value.origin;
        }
        false
    }

    fn own_data_slot(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        field: Property,
    ) -> Option<LocId> {
        let object = &self.facts.origins.objects[base];
        let delivery = self.facts.subscriptions.read(reader, Fact::Origin(base));
        if !matches!(object.name, Origin::Alloc(_))
            || delivery.can_change(self.guards.execution)
            || object.visibility.exposed()
            || self.origin_class(base).is_some()
        {
            return None;
        }
        let mut slot = None;
        for (key, candidate) in self.facts.origins.entries(object.slots) {
            match key {
                Member(Data, k) if k == field => slot = Some(candidate),
                Member(_, k) | Selector::Absent(k) if k.overlaps(field, self.types) => {
                    return None;
                }
                Selector::Prototype | Selector::Integrity => return None,
                _ => {}
            }
        }
        slot
    }

    pub(super) fn reaching_value(&mut self, site: Site, expr: &Expr, ty: Ty) -> Option<Value> {
        let (object @ Expr::LocalGet(id), key) = hir_compat::member(expr)? else {
            return None;
        };
        let name = match key {
            hir_compat::MemberKey::Computed(pos, _) => {
                if let Some(i) = hir_compat::tuple_position(pos)
                    && let Provenance::Known(Members::One(base)) =
                        self.input_at(site, object).origin
                    && let Some(slot) = self.own_data_slot(site.owner, base, Property::Item(i))
                    && let (value, Delivery::Never) = self.subscribed_value(site.owner, slot)
                {
                    return Some(value);
                }
                if self.guards.presence(expr) != Some(crate::narrowing::Presence::Own) {
                    return None;
                }
                let base = self.input_at(site, object);
                let key = self.property_key(site, base.ty, key);
                return Some(Value {
                    ty,
                    origin: self.property_access(site, base.origin, base, key, PropertyOp::Own),
                });
            }
            hir_compat::MemberKey::Named(name, _) => name,
        };
        let source = self.guards.stored(*id, name)?;
        let Provenance::Known(Members::One(base)) = self.input_at(site, object).origin else {
            return None;
        };
        let field = Property::Field(self.types.intern_name(name));
        self.own_data_slot(site.owner, base, field)?;
        self.observations
            .operands
            .get(&Operation::Expression(source))
            .copied()
    }

    pub(super) fn member_effect(
        &mut self,
        site: Site,
        base: Value,
        key: Property,
        access: hir_compat::Access,
        ty: Ty,
    ) -> Provenance {
        let value = match access {
            hir_compat::Access::Read => {
                return self.property_access(site, base.origin, base, key, PropertyOp::Get);
            }
            hir_compat::Access::Assign(expr) => self.input_at(site, expr),
            hir_compat::Access::Update { .. } => {
                self.property_access(site, base.origin, base, key, PropertyOp::Get);
                Value::scalar(ty)
            }
            hir_compat::Access::Delete => {
                self.remove_member(site.owner, base, key);
                return Provenance::EMPTY;
            }
        };
        if self.type_may_be_array(base.ty)
            && (key.overlaps(Property::Element, self.types)
                || matches!(key, Property::Field(name) if self.types.name_str(name) == "length"))
        {
            self.record_holes(site.owner, base.origin);
        }
        self.property_access(site, base.origin, base, key, PropertyOp::Set(value))
    }

    pub(super) fn record_holes(&mut self, owner: InstanceId, array: Provenance) {
        self.store(
            owner,
            array,
            Selector::Absent(Property::Element),
            Value::scalar(Ty::VOID),
        );
    }

    pub(super) fn remove_member(&mut self, owner: InstanceId, base: Value, key: Property) {
        self.mutate(owner, base, Selector::Absent(key), Value::scalar(Ty::VOID));
    }
}
