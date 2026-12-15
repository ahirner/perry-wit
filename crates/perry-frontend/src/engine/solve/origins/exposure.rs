//! Exposed storage is indexed in the scope that can name it. Calls substitute
//! those names before a retained operation can reach the caller's objects.
use super::*;

impl Solver<'_, '_> {
    pub(in crate::engine::solve) fn expose(&mut self, bases: Provenance) {
        let mut pending = self.facts.origins.ids(bases).collect::<Vec<_>>();
        while let Some(id) = pending.pop() {
            let object = &self.facts.origins.objects[id];
            if object.visibility.exposed() {
                continue;
            }
            self.facts.publish(id);
            let object = &mut self.facts.origins.objects[id];
            object.visibility = Visibility::Exposed(object.visibility.next());
            self.facts.mark(Fact::Origin(id));
            if let Some(array) = self.allocation_layout(id) {
                self.facts
                    .observe_dynamic_source(DynamicSource::DynamicArray);
                self.make_dynamic(array);
            }
            let mut rows = self.facts.origins.objects[id].slots;
            while let Some(row) = rows {
                let Projection {
                    key, slot, next, ..
                } = self.facts.origins.slots[row];
                rows = next;
                let value = self.facts.values[slot];
                pending.extend(self.facts.origins.ids(value.origin));
                self.observe_exposed_slot(key, value.ty);
            }
        }
    }

    fn observe_exposed_slot(&mut self, key: Selector, ty: Ty) {
        // A retained closure can reach a capture, but JS cannot read its
        // lexical slot as a property. Boxing it can erase a promise resolver.
        if !matches!(key, Selector::Capture(_)) {
            self.make_dynamic(ty);
        }
    }

    fn require_accessor(&mut self, base: OriginId, key: Property) {
        match self.facts.origins.objects[base].name {
            // Callers share the instruction that allocates the record, including its layout.
            Origin::Alloc(site) => {
                if let Some(SiteResolution::ResultType(ty)) = self.allocation_site(base)
                    && let Some(fields) = self.types.closed_record(ty)
                    && self
                        .types
                        .object_slice(fields)
                        .iter()
                        .any(|f| key.overlaps(Property::Field(f.name), self.types))
                {
                    let allocation = self
                        .facts
                        .intern(Origin::Alloc(Site::new(site.owner, site.operation)));
                    if self.facts.origins.reconfigured.insert(allocation.index()) {
                        self.facts.mark(Fact::Origin(allocation));
                    }
                }
            }
            // A boxed callback can be reached without a direct edge to its caller.
            Origin::Input(owner, Port::Parameter(_) | Port::Receiver)
                if self.instances[owner].invocation == Invocation::Boxed =>
            {
                let name = match key {
                    Property::Field(name) => Some(name),
                    _ => None,
                };
                if self.facts.origins.escaped_accessors.insert(name) {
                    self.facts.mark(Fact::EscapedAccessor(name));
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
        let write = match key {
            Selector::Capture(local) => Some(Write::Local(self.index.locals.rows[local].id)),
            Member(Data, Property::Any) if origin.is_open() => Some(Write::Reentry),
            Member(_, prop) | Selector::Absent(prop) => Some(Write::Property(target, prop)),
            Selector::Prototype => Some(Write::Property(target, Property::Any)),
            _ => None,
        };
        self.update_storage(owner, origin, key, value, write);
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
            if write.is_some() || !matches!(solver.facts.origins.objects[base].name, Origin::Alloc(_)) {
                solver.record_timing(Fact::Storage(slot));
            }
            // Escaping closures and exports can write a capture without a call in the
            // allocating body. Constrain its physical field without importing a foreign port.
            if let Origin::Load(_, Selector::Capture(local), _) = solver.facts.origins.objects[base].name
                && matches!(key, Member(Data, Property::Field(_)) | Selector::Absent(_))
                && let Some(binding) = solver.local_location(owner, local)
            {
                let targets = solver.subscribed_value(owner, binding).origin;
                solver.for_origins(targets, |solver, target| {
                    if matches!(solver.facts.origins.objects[target].name, Origin::Alloc(_)) {
                        let storage = solver.facts.slot(Target::Named(target), key);
                        solver.record_timing(Fact::Storage(storage));
                        solver.write_loc(storage, value.ty);
                    }
                });
            }
            if let Member(Getter | Setter, property) = key
                && !matches!(property, Property::Symbol(_))
            {
                solver.require_accessor(base, property);
            }
            if !solver.facts.write_slot(solver.types, slot, value) {
                return;
            }
            // An erased key and payload invalidate a proof without supplying a layout.
            if key.overlaps(Member(Data, Property::Element), solver.types)
                && (key != Member(Data, Property::Any) || value.ty != Ty::DYNAMIC)
                && let Some(array) = solver.allocation_layout(base)
                && let Some(loc) = solver.types.array_storage_loc(array)
            {
                let recursive = matches!(solver.types.kind(array), TyKind::Cell { .. })
                    && matches!(solver.types.kind(value.ty), TyKind::Cell { kind, .. } if kind.is_array())
                    && value.origin == Provenance::one(base);
                solver.write_cell(loc, if recursive { array } else { value.ty });
            }
            let aliases_field = match key {
                Member(Data, Property::Index) | Member(Data, Property::Element) | Member(Data, Property::Item(_)) | Selector::Absent(_) => true,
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
                    let needed = solver.types.field_storage(solver.facts[loc], value.ty);
                    solver.facts.write(solver.types, loc, needed);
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
        for i in 0.. {
            let Some(word) = origin.members().words(&self.facts.origins.sets).nth(i) else {
                break;
            };
            for id in word.ids() {
                visit(self, id);
            }
        }
    }
}
