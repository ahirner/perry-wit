//! Exposed storage is indexed in the scope that can name it. Calls substitute
//! those names before a retained operation can reach the caller's objects.
use super::*;
use crate::engine::types::PropertiesId;

impl Solver<'_, '_> {
    #[inline]
    pub(in crate::engine::solve) fn expose(&mut self, bases: Provenance) {
        let mut pending = Vec::new();
        let mut next = Some(bases.members());
        while let Some(members) = next {
            match members {
                Members::Empty => {}
                Members::One(id) => self.expose_object(id, &mut pending),
                Members::Set(id) => {
                    let origins = &mut self.facts.origins;
                    if origins.exposed_sets.insert(id.index()) {
                        match origins.sets.node(id) {
                            OriginNode::Words((start, end)) => {
                                for mut word in origins.sets.pool()[start..end].iter().copied() {
                                    pending.extend(
                                        std::iter::from_fn(|| word.pop()).map(Members::One),
                                    );
                                }
                            }
                            OriginNode::Fork(_, sets) => pending.extend(sets.map(Members::Set)),
                        }
                    }
                }
            }
            next = pending.pop();
        }
    }

    fn expose_object(&mut self, id: OriginId, pending: &mut Vec<Members>) {
        if self.facts.origins.objects[id].visibility.exposed() {
            return;
        }
        self.facts.publish(id);
        self.facts.origins.objects[id].visibility = Visibility::Exposed;
        self.facts.mark(Fact::Origin(id));
        if let Some(array) = self.allocation_layout(id) {
            self.facts.add_source(DynamicSource::DynamicArray);
            self.make_dynamic(array);
        }
        if self.index.has_class_inheritance
            && let Origin::Input(owner, Port::Class(class, home)) =
                self.facts.origins.objects[id].name
            && let Some(parent) = self.index.class(class).parent
        {
            pending.push(self.facts.input(owner, Port::Class(parent, home)).members());
        }
        let mut rows = Cursor::All(self.facts.origins.objects[id].slots);
        while let Some((key, slot)) = rows.entry(&self.facts.origins.slots) {
            let value = self.facts.values[slot];
            let members = value.origin.members();
            if members != Members::Empty {
                pending.push(members);
            }
            self.observe_exposed_slot(key, value.ty);
        }
    }

    fn observe_exposed_slot(&mut self, key: Selector, ty: Ty) {
        // A retained closure can reach a capture, but JS cannot read its
        // lexical slot as a property. Boxing it can erase a promise resolver.
        if !matches!(key, Selector::Capture(_)) {
            self.make_dynamic(ty);
        }
    }

    pub(super) fn affects_array(&self, key: Property) -> bool {
        key.overlaps(Property::Element, self.types)
            || matches!(key, Property::Field(name) if self.types.name_str(name) == "length")
    }

    fn reaches(&self, key: Property, slots: PropertiesId) -> bool {
        (self.types.object_slice(slots).iter())
            .any(|slot| key.overlaps(Property::Field(slot.name), self.types))
    }

    pub(in crate::engine::solve) fn reconfigure_shared(&mut self) {
        for base in self.facts.origins.objects.ids() {
            let record = self.allocation_record(base).and_then(|loc| {
                let layout = self.facts.resolve(loc).1;
                self.shared_record(self.types.closed_record(layout)?)
            });
            let Some(slots) = record else {
                continue;
            };
            let mut rows = Cursor::All(self.facts.origins.objects[base].slots);
            while let Some((key, _)) = rows.entry(&self.facts.origins.slots) {
                if key
                    .reconfigured()
                    .is_some_and(|key| self.reaches(key, slots))
                {
                    self.facts.require_properties(base);
                    break;
                }
            }
        }
    }

    fn reconfigure(&mut self, base: OriginId, key: Property) {
        match self.facts.origins.objects[base].name {
            Origin::Alloc(Site {
                operation: Operation::External(_),
                ..
            }) if self.affects_array(key) => self.facts.require_properties(base),
            Origin::Alloc(_) => {
                let affects = match self.allocation_site(base) {
                    Some(SiteResolution::ResultType(ty))
                        if matches!(self.types.kind(ty), TyKind::Tuple(_)) =>
                    {
                        self.affects_array(key)
                    }
                    Some(SiteResolution::ResultType(ty)) => {
                        (self.types.closed_record(ty)).is_some_and(|slots| self.reaches(key, slots))
                    }
                    Some(SiteResolution::TypedArray(_)) => self.affects_array(key),
                    _ => false,
                };
                if affects {
                    self.facts.require_properties(base);
                }
            }
            Origin::Input(owner, Port::Parameter(_) | Port::Receiver) => {
                let array = self.affects_array(key);
                if array {
                    self.facts.require_properties(base);
                }
                // Boxed callbacks can be reached without a direct edge to their caller.
                if !self.instances[owner].invocation.boxed() {
                    return;
                }
                self.facts.modified(Change::Descriptor, key);
                if array {
                    self.facts.add_source(DynamicSource::ReconfiguredArray);
                }
            }
            _ => {}
        }
    }

    /// The effect carries the element after conversion to a fixed array view.
    /// The assignment expression itself still returns its original operand.
    pub(in crate::engine::solve) fn mutate(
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
        let origin = base.origin;
        let target = match origin {
            Provenance::Known(Members::One(id))
                if matches!(self.facts.origins.objects[id].name, Origin::Alloc(_)) =>
            {
                Some(id)
            }
            _ => None,
        };
        let site = self.body(owner);
        let native = key == Selector::Prototype && self.may_resolve_natively(base);
        if !matches!(key, Member(_, Property::Element | Property::Item(_))) {
            let mut written = Homes::default();
            for &receiver in self.types.alternatives(&base.ty) {
                written.insert(self.direct_homes(self.types.kind(receiver)));
            }
            self.facts.reach(written);
        }
        self.facts.changes.install(
            site,
            origin,
            native,
            key,
            &mut self.facts.subscriptions,
            &mut self.facts.pending,
        );
        let write = self.write_effect(origin, target, key);
        self.update_storage(owner, origin, key, value, write);
    }

    pub(super) fn body(&self, id: InstanceId) -> property::Body {
        let instance = &self.instances[id];
        property::Body {
            invocation: instance.invocation,
            runtime: self.index.in_runtime(instance.template),
            constructor: self
                .index
                .view(instance.template)
                .kind
                .constructs_instance(),
            hosted: instance.hosted,
        }
    }

    pub(super) fn apply_residual(&mut self, owner: InstanceId, key: Selector, value: Value) {
        let write = self.write_effect(Provenance::UNKNOWN, None, key);
        self.update_storage(owner, Provenance::UNKNOWN, key, value, write);
    }

    fn write_effect(
        &self,
        origin: Provenance,
        target: Option<OriginId>,
        key: Selector,
    ) -> Option<Write> {
        match key {
            Selector::Capture(local) => Some(Write::Local(self.index.locals.rows[local].id)),
            Selector::Reentry => Some(Write::Reentry),
            Member(Data, Property::Any) if origin.is_open() => Some(Write::Reentry),
            Member(_, prop) | Selector::Absent(prop) => Some(Write::Property(target, prop)),
            Selector::Prototype => Some(Write::Property(target, Property::Any)),
            _ => None,
        }
    }

    pub(in crate::engine::solve) fn store(
        &mut self,
        owner: InstanceId,
        bases: Provenance,
        key: Selector,
        value: Value,
    ) {
        self.update_storage(owner, bases, key, value, None);
    }

    fn update_storage(
        &mut self,
        owner: InstanceId,
        bases: Provenance,
        key: Selector,
        value: Value,
        write: Option<Write>,
    ) {
        if let Some(write) = write {
            self.record_effect(owner, write);
        }
        if value == Value::pending(Ty::BOTTOM) && !matches!(key, Selector::Capture(_)) {
            return;
        }
        self.for_origins(bases, |solver, base| {
            let slot = solver.facts.slot(Target::Named(base), key);
            if write.is_some()
                || !matches!(solver.facts.origins.objects[base].name, Origin::Alloc(_))
            {
                solver.record_timing(Fact::Storage(slot));
            }
            // Escaping closures and exports can write a capture without a call in the
            // allocating body. Constrain its physical field without importing a foreign port.
            if let Origin::Load(_, Selector::Capture(local), _) =
                solver.facts.origins.objects[base].name
                && matches!(key, Member(Data, Property::Field(_)) | Selector::Absent(_))
                && let Some(binding) = solver.local_location(owner, local)
            {
                let targets = solver.subscribed_value(owner, binding).0.origin;
                solver.for_origins(targets, |solver, target| {
                    if matches!(solver.facts.origins.objects[target].name, Origin::Alloc(_)) {
                        let storage = solver.facts.slot(Target::Named(target), key);
                        solver.record_timing(Fact::Storage(storage));
                        solver.write_loc(storage, value.ty);
                    }
                });
            }
            if let Some(property) = key.reconfigured() {
                solver.reconfigure(base, property);
            }
            let changed = solver.facts.write_slot(solver.types, slot, value);
            // An erased key and payload invalidate a proof without supplying a layout.
            if (changed || solver.types.may_reference(value.ty))
                && key.overlaps(Member(Data, Property::Element), solver.types)
                && (key != Member(Data, Property::Any) || value.ty != Ty::DYNAMIC)
                && let Some(array) = solver.allocation_layout(base)
                && let Some(loc) = solver.types.array_storage_loc(array)
            {
                let (root, stored) = solver.facts.read_layout(loc);
                if solver.needs_array_properties(owner, stored, value.origin) {
                    solver.facts.set(root, Ty::DYNAMIC);
                } else if changed {
                    solver.write_cell(loc, value.ty);
                }
            }
            if !changed {
                return;
            }
            if matches!(key, Member(Data, _) | Selector::Absent(_))
                && let Some(loc) = solver.allocation_record(base)
            {
                let layout = solver.facts.resolve(loc).1;
                let fields = (solver.types.record_fields(layout)).map(<[_]>::to_vec);
                for field in fields.into_iter().flatten() {
                    if key.overlaps(Member(Data, Property::Field(field.name)), solver.types) {
                        let name = solver.types.name_str(field.name).to_owned();
                        solver.write_slot(owner, loc, &name, value.ty);
                    }
                }
            }
            let aliases_field = match key {
                Member(Data, Property::Index)
                | Member(Data, Property::Element)
                | Member(Data, Property::Item(_))
                | Selector::Absent(_) => true,
                Member(Data, Property::Field(_)) => value.ty == Ty::VOID,
                _ => false,
            };
            if aliases_field
                && let Some(SiteResolution::ClassNew(class)) = solver.allocation_site(base)
            {
                let instance = &solver.class_insts[class];
                let fields = &solver.index.class(instance.class).fields;
                for (&(field, _), loc) in fields.iter().zip(instance.field_locs.locations()) {
                    let name = solver.types.intern_name(&field.name);
                    if hir_compat::hidden_field(field)
                        || !key.overlaps(Member(Data, Property::Field(name)), solver.types)
                    {
                        continue;
                    }
                    let stored = solver.stored_layout(solver.facts[loc], value.ty);
                    solver.write_loc(loc, stored);
                }
            }
            if solver.facts.origins.objects[base].visibility.exposed() {
                solver.expose(value.origin);
                solver.observe_exposed_slot(key, value.ty);
            }
        });
        if bases.is_open() {
            let slot = self.facts.slot(Target::Residual(owner), key);
            self.record_timing(Fact::Storage(slot));
            self.expose(value.origin);
            self.facts.write_slot(self.types, slot, key.residual(value));
        }
    }

    pub(super) fn for_origins(
        &mut self,
        origin: Provenance,
        mut visit: impl FnMut(&mut Self, OriginId),
    ) {
        let mut ids = origin.members().walk();
        while let Some(id) = ids.next(&self.facts.origins.sets) {
            visit(self, id);
        }
    }
}
