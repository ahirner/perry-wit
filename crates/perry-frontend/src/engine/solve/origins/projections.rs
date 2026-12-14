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
        if parents.is_empty() {
            return bases;
        }
        parents.push(bases);
        self.facts.origins.union(&parents)
    }

    pub(super) fn load(&mut self, site: Site, bases: Provenance, key: Selector) -> Provenance {
        let reader = site.owner;
        let bases = if key.is_property() {
            self.lookup_chain(reader, bases)
        } else {
            bases
        };
        let slot = match key {
            Selector::Own(name) => name.map_or(Selector::Any, Selector::Field),
            _ => key,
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
                    || !matches!(self.facts.origins.objects[id].name, Origin::Alloc(_)))
            {
                pending.push(Provenance::one(id));
            }
            sources.extend(
                self.facts
                    .projections(self.types, &mut self.subscriptions, reader, target, slot)
                    .map(|(_, value)| value.origin),
            );
        }
        if !pending.is_empty() {
            let bases = self.facts.origins.union(&pending);
            // The lexical slot identifies a capture even when several expressions
            // read it. Once a closure supplies the frame, keep its call context.
            let site = if let Members::One(id) = bases.members() {
                let frame = Site::new(reader, Operation::Frame);
                match (self.facts.origins.objects[id].name, key) {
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
            sources.push(Provenance::one(load));
        }
        if matches!(
            key,
            Selector::Field(_) | Selector::Index | Selector::Symbol(_) | Selector::Any
        ) {
            self.inherited_methods(reader, bases, key, |solver, code| {
                sources.push(solver.facts.input(reader, Port::Function(code)));
            });
        }
        self.facts.origins.union(&sources)
    }

    pub(super) fn constructor_origin(&mut self, reader: InstanceId, class: ClassId) -> Provenance {
        let base = self.facts.input(reader, Port::Class(class));
        let mut current = base;
        for parent in self.index.ancestry(class).skip(1) {
            let next = self.facts.input(reader, Port::Class(parent));
            self.store(reader, current, Selector::Prototype, Value::dynamic(next));
            current = next;
        }
        base
    }

    pub(super) fn static_key(&mut self, class: ClassId, key: hir_compat::FieldKey<'_>) -> Selector {
        use hir_compat::FieldKey::*;
        match key {
            Public(name) | Capture(name) => Selector::Field(self.types.intern_name(name)),
            Private(name) => Selector::Field(
                self.types
                    .intern_name(&perry_hir::private_names::private_value_key(class.0, name)),
            ),
            Computed(_) => Selector::Index,
        }
    }

    pub(super) fn class_member_arm(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        name: NameId,
        kind: MemberKind,
    ) -> Option<BoxedId> {
        let (class, home) = match self.facts.origins.objects[base].name {
            Origin::Input(_, Port::Class(id)) => (id, ClassHome::Constructor),
            Origin::Alloc(_) => match self.allocation_site(base)? {
                SiteResolution::ClassValue(id, _) => {
                    (self.class_insts[id].class, ClassHome::Constructor)
                }
                SiteResolution::ClassNew(id) => (self.class_insts[id].class, ClassHome::Prototype),
                _ => return None,
            },
            _ => return None,
        };
        let template = self
            .index
            .class_members(class, home, self.types.name_str(name))
            .find_map(|(k, t)| (k == kind).then_some(t))?;
        self.subscriptions.read(reader, Fact::Dynamic(template));
        self.template_uses[template].arm
    }

    fn inherited_methods(
        &mut self,
        reader: InstanceId,
        objects: Provenance,
        key: Selector,
        mut visit: impl FnMut(&mut Self, Code),
    ) {
        let mut homes = Homes::default();
        self.for_origins(objects, |solver, base| {
            if let Selector::Field(name) = key
                && let Some(arm) = solver.class_member_arm(reader, base, name, MemberKind::Method)
            {
                visit(solver, Code::Arm(arm));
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
                    BuiltinKey::Name(name) => Selector::Field(self.types.intern_name(name)),
                    BuiltinKey::Symbol(name) => self.symbol_selector(name),
                    _ => continue,
                };
                if !key.overlaps(selector, self.types) {
                    continue;
                }
                self.facts.flags.homes.insert(Homes::of(home.chain()));
                self.subscriptions.read(reader, Fact::Dynamic(template));
                if let Some(arm) = self.template_uses[template].arm {
                    visit(self, Code::Arm(arm));
                }
            }
        }
    }

    fn symbol_selector(&mut self, name: &'static str) -> Selector {
        self.selector(
            Ty::DYNAMIC,
            hir_compat::MemberKey::Computed(&Expr::WellKnownSymbol(name), 0),
        )
    }

    pub(super) fn selector(&mut self, receiver: Ty, key: hir_compat::MemberKey<'_>) -> Selector {
        if let hir_compat::MemberKey::Computed(expr, _) = key {
            if let Some(name) = expr.known_symbol() {
                return Selector::Symbol(Some(self.types.intern_name(&name)));
            }
            let ty = self.operand(expr).ty;
            if ty == Ty::SYMBOL {
                return Selector::Symbol(None);
            }
            if let activation::Key::Name(name) = self.key(ty) {
                return Selector::Field(self.types.intern_name(name.get(self.ctx)));
            }
        }
        let ty = self.types.strip_nullish(receiver).0;
        let kind = self.types.kind(ty);
        if matches!(kind, TyKind::Object { index: Some(_), .. }) {
            return Selector::Index;
        }
        let position = match key {
            hir_compat::MemberKey::Named(name, _) => {
                perry_mir::array_index(name.as_bytes()).map(|i| i as usize)
            }
            hir_compat::MemberKey::Computed(expr, _) => hir_compat::tuple_position(expr),
        };
        if let Some(i) = position {
            return match kind {
                TyKind::Array(_) | TyKind::Cell { .. } => Selector::Element,
                TyKind::ClassInst(_) | TyKind::Object { .. } => {
                    Selector::Field(self.types.intern_name(&i.to_string()))
                }
                _ => Selector::Item(i),
            };
        }
        match key {
            hir_compat::MemberKey::Named(name, _) => Selector::Field(self.types.intern_name(name)),
            hir_compat::MemberKey::Computed(expr, _) if self.is_index(self.operand(expr).ty) => {
                Selector::Element
            }
            hir_compat::MemberKey::Computed(..)
                if matches!(kind, TyKind::Object { .. } | TyKind::ClassInst(_)) =>
            {
                Selector::Index
            }
            hir_compat::MemberKey::Computed(..) => Selector::Any,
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
            Probe::Field(name) => (Selector::Field(name), true),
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
                    key.overlaps(p.key, solver.types) && (opaque || p.key != Selector::Any)
                });
            if !present && !matches!(object.name, Origin::Alloc(_)) {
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
                if row.key == Selector::Any || !key.overlaps(row.key, self.types) {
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
    ) {
        if let Some((reader, Some(expr))) = self.active_site {
            let site = Site::new(reader, Operation::Expression(expr));
            let base = self.facts.intern(Origin::Alloc(site));
            for (key, ty) in fields {
                *ty = self.field_layout(reader, base, key, *ty);
            }
        }
    }

    pub(in crate::engine::solve) fn closed_object(&mut self, mut props: Vec<ObjectProp>) -> Ty {
        self.projected_fields(
            props
                .iter_mut()
                .map(|field| (Selector::Field(field.name), &mut field.ty)),
        );
        self.types.object(&props, None)
    }

    pub(super) fn member_effect(
        &mut self,
        site: Site,
        base: Value,
        key: Selector,
        access: hir_compat::Access,
        ty: Ty,
    ) -> Provenance {
        let value = match access {
            hir_compat::Access::Read => return self.load(site, base.origin, key),
            hir_compat::Access::Assign(expr) => self.operand(expr),
            hir_compat::Access::Update { .. } => Value::scalar(ty),
            hir_compat::Access::Delete => {
                self.remove_member(site.owner, base, key);
                return Provenance::EMPTY;
            }
        };
        self.store_member(site.owner, base, key, value);
        value.origin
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
        if key == Selector::Element && value.ty == Ty::DYNAMIC {
            let array = self.types.strip_nullish(base.ty).0;
            if let TyKind::Array(element) = self.types.kind(array)
                && self.types.tracked_array(array).is_none()
                && self.types.fixes_layout(element)
            {
                value.ty = element;
            }
        }
        self.store(owner, base.origin, key, value);
    }

    pub(super) fn remove_member(&mut self, owner: InstanceId, base: Value, key: Selector) {
        let removed = match key {
            Selector::Field(name) => Selector::Absent(Some(name)),
            Selector::Item(i) => Selector::Absent(Some(self.types.intern_name(&i.to_string()))),
            Selector::Symbol(_) => key,
            _ => Selector::Absent(None),
        };
        self.store(owner, base.origin, removed, Value::scalar(Ty::VOID));
    }
}
