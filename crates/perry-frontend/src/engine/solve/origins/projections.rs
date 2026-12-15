//! Reads follow explicit prototype links. Copies and writes use only the receiver's slots.
use super::*;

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
        debug_assert_eq!(self.active_site.map(|(owner, _)| owner), Some(reader));
        if let Some(&chain) = self.observations.chains.get(&bases) {
            return chain;
        }
        let origins = &self.facts.origins;
        let mut parents = Vec::new();
        let mut next = 0;
        let mut current = bases;
        loop {
            for target in origins.targets(reader, current) {
                for (_, parent) in self.facts.projections(
                    self.types,
                    &mut self.subscriptions,
                    reader,
                    target,
                    Selector::Prototype,
                ) {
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
        self.observations.chains.insert(bases, chain);
        chain
    }

    pub(super) fn load(&mut self, site: Site, bases: Provenance, key: Selector) -> Provenance {
        let reader = site.owner;
        debug_assert_eq!(self.active_site.map(|(owner, _)| owner), Some(reader));
        let (data, bases) = match self.observations.reads.get(&(bases, key)) {
            Some(&read) => read,
            None => {
                let read = self.read_projection(reader, bases, key);
                self.observations.reads.insert((bases, key), read);
                read
            }
        };
        if bases == Provenance::Pending {
            return data;
        }
        // The lexical slot identifies a capture even when several expressions
        // read it. Once a closure supplies the frame, keep its call context.
        let site = if let Members::One(id) = bases.members() {
            let frame = Site::new(reader, Operation::Frame);
            match (self.facts.origins.objects[id].name, key) {
                // A single copy can call several getters. Project each call's
                // completion separately even when the source expression is shared.
                (Origin::Invoke(call), _) => Site::new(reader, Operation::Invocation(call)),
                (Origin::Input(_, Port::Environment(_)), Selector::Capture(_)) => frame,
                (Origin::Load(source, Selector::Capture(local), _), _) if source == frame => {
                    Site::new(reader, Operation::Binding(local))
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
        let mut sources = Vec::new();
        let mut pending = Vec::new();
        // Only a caller can supply a deferred projection. The module has none.
        let defer = self.facts.origins.module != Some(reader);
        if bases.is_open() {
            sources.push(Provenance::UNKNOWN);
        }
        for target in self.facts.origins.targets(reader, bases) {
            // A caller can send a value into a frame allocated in this body.
            if defer
                && let Target::Named(id) = target
                && (key == Selector::Sent
                    || match self.facts.origins.objects[id].name {
                        Origin::Alloc(_) => match key {
                            Selector::Capture(local) => self.index.locals.rows[local]
                                .flags
                                .contains(LocalFlags::WRITTEN_FROM_CLOSURE),
                            Member(..)
                            | Selector::Own(..)
                            | Selector::Enumerated(..)
                            | Selector::Prototype
                            | Selector::CollectionKey
                            | Selector::CollectionValue => {
                                self.facts.origins.objects[id].callback_input
                            }
                            _ => false,
                        },
                        Origin::Invoke(call) => {
                            let loc = self.facts.origins.calls[call].deferred;
                            self.subscriptions.read(reader, Fact::Storage(loc));
                            self.facts.values[loc].origin.members() != Members::Empty
                        }
                        _ => true,
                    })
            {
                pending.push(Provenance::one(id));
            }
            sources.extend(
                self.facts
                    .projections(self.types, &mut self.subscriptions, reader, target, key)
                    .map(|(_, value)| value.origin),
            );
        }
        if let Member(..) = key {
            self.inherited_methods(reader, bases, key, |solver, arm| {
                sources.push(solver.facts.input(reader, Port::Function(arm)));
            });
        }
        (
            self.facts.origins.union(&sources),
            self.facts.origins.union(&pending),
        )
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
    ) -> Rc<PropertySet> {
        debug_assert_eq!(self.active_site.map(|(owner, _)| owner), Some(reader));
        let key = (bases, inventory);
        if let Some(properties) = self.observations.inventories.get(&key) {
            return Rc::clone(properties);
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
            solver.subscriptions.read(reader, Fact::Origin(base));
            let object = &solver.facts.origins.objects[base];
            let rows = object.slots;
            if !object.local_properties() {
                let slot = solver
                    .facts
                    .slot(Target::Named(base), Selector::Inspect(inventory));
                solver.subscriptions.read(reader, Fact::Storage(slot));
                if let Some(keys) = solver.facts.origins.candidates.get(&slot) {
                    properties.extend(keys.iter().copied());
                }
            }
            for row in solver.facts.origins.entries(rows) {
                if let Member(part, k) = row.key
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
        let properties = Rc::new(properties);
        self.observations
            .inventories
            .insert(key, Rc::clone(&properties));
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
                    solver.subscriptions.read(reader, Fact::Dynamic(template));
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
                    BuiltinKey::Symbol(name) => self.symbol_selector(name),
                    _ => continue,
                };
                if !key.overlaps(selector, self.types) {
                    continue;
                }
                self.facts.flags.homes.insert(Homes::of(home.chain()));
                self.subscriptions.read(reader, Fact::Dynamic(template));
                if let Some(arm) = self.template_uses[template].arm {
                    visit(self, arm);
                }
            }
        }
    }

    fn symbol_selector(&mut self, name: &'static str) -> Selector {
        Member(
            Data,
            self.property_key(
                Ty::DYNAMIC,
                hir_compat::MemberKey::Computed(&Expr::WellKnownSymbol(name), 0),
            ),
        )
    }

    pub(super) fn property_key(
        &mut self,
        receiver: Ty,
        key: hir_compat::MemberKey<'_>,
    ) -> Property {
        if let hir_compat::MemberKey::Computed(expr, _) = key {
            if let Some(name) = expr.known_symbol() {
                return Property::Symbol(Some(self.types.intern_name(&name)));
            }
            let value = self.operand(expr);
            if let Provenance::Names(id) = value.origin {
                return Property::Names(id);
            }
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
            hir_compat::MemberKey::Computed(expr, _) if self.is_index(self.operand(expr).ty) => {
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
            Probe::Callable => {
                let mut possible = false;
                self.for_origins(objects, |solver, id| {
                    possible = possible || solver.callable(reader, id)
                });
                return possible;
            }
            Probe::Field(name) => (Member(Data, Property::Field(name)), true),
            Probe::Iterator => (self.symbol_selector("iterator"), false),
        };
        let objects = self.lookup_chain(reader, objects);
        let mut present = opaque && (objects.is_open() || objects == Provenance::EMPTY);
        self.for_origins(objects, |solver, base| {
            if present {
                return;
            }
            let object = &solver.facts.origins.objects[base];
            solver.subscriptions.read(reader, Fact::Origin(base));
            present = opaque && object.visibility.exposed()
                || solver.facts.origins.entries(object.slots).any(|p| {
                    matches!(p.key, Member(_, k) if key.overlaps(Member(Data, k), solver.types) && (opaque || k != Property::Any))
                });
            if !present && !object.local_properties() {
                let slot = solver
                    .facts
                    .slot(Target::Named(base), Selector::Lookup(probe));
                present = solver.read_loc(slot, reader) != Ty::BOTTOM;
            }
        });
        if !present {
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
        self.subscriptions.read(reader, Fact::Origin(base));
        self.facts
            .origins
            .entries(self.facts.origins.objects[base].slots)
            .fold(initial, |layout, row| {
                if row.key == Member(Data, Property::Any) || !key.overlaps(row.key, self.types) {
                    return layout;
                }
                self.subscriptions.read(reader, Fact::Storage(row.slot));
                let value = self.facts.values[row.slot];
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
        fields: impl IntoIterator<Item = (Selector, &'a mut Ty)>,
    ) -> Option<(InstanceId, OriginId)> {
        let (reader, Some(expr)) = self.active_site? else {
            return None;
        };
        let site = Site::new(reader, Operation::Expression(expr));
        let base = self.facts.intern(Origin::Alloc(site));
        for (key, ty) in fields {
            *ty = self.field_layout(reader, base, key, *ty);
        }
        Some((reader, base))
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
        let closed = keys.iter().all(|&(part, k)| {
            part == Data
                && matches!(k,Property::Field(field) if fields.iter().any(|p|p.name==field))
        });
        closed.then_some(fields)
    }

    pub(in crate::engine::solve) fn closed_object(&mut self, mut props: Vec<ObjectProp>) -> Ty {
        let allocation = self.projected_fields(
            props
                .iter_mut()
                .map(|field| (Member(Data, Property::Field(field.name)), &mut field.ty)),
        );
        if !props.is_empty()
            && let Some((reader, base)) = allocation
        {
            let origins = &self.facts.origins;
            if origins.reconfigured.contains(base.index())
                || origins.objects[base].visibility.exposed()
                    && std::iter::once(None)
                        .chain(props.iter().map(|p| Some(p.name)))
                        .any(|key| {
                            self.subscriptions.read(reader, Fact::EscapedAccessor(key));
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
        target: Option<OriginId>,
        key: Property,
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
        let mut path = self.subscribed_value(reader, loc).origin;
        for name in fields {
            let Provenance::Known(Members::One(base)) = path else {
                return true;
            };
            let field = Property::Field(self.types.intern_name(name));
            if target.is_none_or(|id| id == base)
                && (key.overlaps(field, self.types)
                    || name == "length" && key.overlaps(Property::Element, self.types))
            {
                return true;
            }
            let Some(slot) = self.own_data_slot(reader, base, field) else {
                return true;
            };
            path = self.subscribed_value(reader, slot).origin;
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
        self.subscriptions.read(reader, Fact::Origin(base));
        if !object.local_properties()
            || object.visibility.exposed()
            || self.origin_class(base).is_some()
        {
            return None;
        }
        let mut slot = None;
        for row in self.facts.origins.entries(object.slots) {
            match row.key {
                Member(Data, k) if k == field => slot = Some(row.slot),
                Member(_, k) | Selector::Absent(k) if k.overlaps(field, self.types) => {
                    return None;
                }
                Selector::Prototype | Selector::Integrity => return None,
                _ => {}
            }
        }
        slot
    }

    pub(super) fn reaching_value(
        &mut self,
        s: &EvalState<'_>,
        site: Site,
        expr: &Expr,
    ) -> Option<Provenance> {
        let (object @ Expr::LocalGet(id), key) = hir_compat::member(expr)? else {
            return None;
        };
        let name = match key {
            hir_compat::MemberKey::Computed(..) => {
                if s.guards.presence(expr) != Some(crate::narrowing::Presence::Own) {
                    return None;
                }
                let base = self.operand(object);
                let key = self.property_key(base.ty, key);
                return Some(self.property_access(site, base.origin, base, key, PropertyOp::Own));
            }
            hir_compat::MemberKey::Named(name, _) => name,
        };
        let source = s.guards.stored(*id, name)?;
        let Provenance::Known(Members::One(base)) = self.operand(object).origin else {
            return None;
        };
        let field = Property::Field(self.types.intern_name(name));
        self.own_data_slot(s.inst, base, field)?;
        Some(self.operands.get(&source)?.origin)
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
            hir_compat::Access::Assign(expr) => self.operand(expr),
            hir_compat::Access::Update { .. } => {
                self.property_access(site, base.origin, base, key, PropertyOp::Get);
                Value::scalar(ty)
            }
            hir_compat::Access::Delete => {
                self.remove_member(site.owner, base, key);
                return Provenance::EMPTY;
            }
        };
        self.property_access(site, base.origin, base, key, PropertyOp::Set(value))
    }

    /// The effect carries the element after conversion to a fixed array view.
    /// The assignment expression itself still returns its original operand.
    pub(in crate::engine::solve) fn store_member(
        &mut self,
        owner: InstanceId,
        base: Value,
        key: Selector,
        mut value: Value,
    ) {
        if key == Member(Data, Property::Element) && value.ty == Ty::DYNAMIC {
            let array = self.types.strip_nullish(base.ty).0;
            if let TyKind::Array(element) = self.types.kind(array)
                && self.types.tracked_array(array).is_none()
                && self.types.fixes_layout(element)
            {
                value.ty = element;
            }
        }
        self.invalidate_store(owner, base.origin, key);
        self.store(owner, base.origin, key, value);
    }

    pub(super) fn remove_member(&mut self, owner: InstanceId, base: Value, key: Property) {
        self.invalidate_store(owner, base.origin, Selector::Absent(key));
        self.store(
            owner,
            base.origin,
            Selector::Absent(key),
            Value::scalar(Ty::VOID),
        );
    }
}
