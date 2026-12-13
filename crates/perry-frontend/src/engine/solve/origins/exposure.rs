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
            let owner = self.facts.origins.owner(object.name);
            self.facts.publish(owner, id);
            let object = &mut self.facts.origins.objects[id];
            object.visibility = Visibility::Exposed(object.visibility.next());
            self.facts.mark(Fact::Origin(id));
            self.facts.mark(Fact::Effects(owner));
            if let Some(array) = self.allocation_layout(id) {
                self.facts
                    .observe_dynamic_source(DynamicSource::DynamicArray);
                self.make_dynamic(array);
            }
            let mut rows = self.facts.origins.objects[id].slots;
            while let Some(row) = rows {
                let Projection { key, slot, next } = self.facts.origins.slots[row];
                rows = next;
                if key == Selector::Methods {
                    continue;
                }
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

    pub(in crate::engine::solve) fn store(
        &mut self,
        owner: InstanceId,
        bases: Provenance,
        key: Selector,
        value: Value,
    ) {
        if value == Value::pending(Ty::BOTTOM) && !matches!(key, Selector::Capture(_)) {
            return;
        }
        self.for_origins(bases, |solver, base| {
            let slot = solver.facts.slot(Target::Named(base), key);
            if !solver.facts.write_slot(solver.types, slot, value) {
                return;
            }
            // Typed element writes already constrain the receiver's view. An erased
            // key and payload together can invalidate a proof but supply no layout.
            if key.overlaps(Selector::Element)
                && (key != Selector::Any || value.ty != Ty::DYNAMIC)
                && let Some(array) = solver.allocation_layout(base)
                && let Some(loc) = solver.types.array_storage_loc(array)
                && (key != Selector::Element || matches!(solver.types.kind(array), TyKind::Cell { .. }))
            {
                let recursive = matches!(solver.types.kind(array), TyKind::Cell { .. })
                    && matches!(solver.types.kind(value.ty), TyKind::Cell { kind, .. } if kind.is_array())
                    && value.origin == Provenance::one(base);
                solver.write_cell(loc, if recursive { array } else { value.ty });
            }
            if (key == Selector::Index || matches!(key, Selector::Field(_)) && value.ty == Ty::VOID)
                && let Some(SiteResolution::ClassNew(class)) = solver.allocation_site(base)
            {
                let instance = &solver.class_insts[class];
                let fields = &solver.index.class(instance.class).fields;
                for (&(field, _), loc) in fields.iter().zip(instance.field_locs.locations()) {
                    if hir_compat::hidden_field(field)
                        || matches!(key, Selector::Field(name) if solver.types.name_str(name) != field.name)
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
            self.facts.write_slot(self.types, slot, value);
            self.expose(value.origin);
        }
    }

    /// Keep a residual write for future objects. Only visit the names added
    /// since the previous unrestricted operation in this scope.
    pub(super) fn expose_all(&mut self, owner: InstanceId) {
        self.subscriptions.read(owner, Fact::Inventory(owner));
        let scope = &mut self.facts.origins.scopes[owner];
        let mut fresh = scope.fresh.take();
        if !std::mem::replace(&mut scope.unrestricted, true) {
            self.facts.mark(Fact::Effects(owner));
        }
        while let Some(id) = fresh {
            fresh = self.facts.origins.objects[id].previous;
            self.expose(Provenance::one(id));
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
