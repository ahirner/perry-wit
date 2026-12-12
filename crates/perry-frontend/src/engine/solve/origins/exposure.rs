//! Exposed storage is indexed in the scope that can name it. Calls substitute
//! those names before a retained operation can reach the caller's objects.
use super::*;

impl Solver<'_, '_> {
    pub(in crate::engine::solve) fn expose(&mut self, bases: Refs) {
        let mut pending = self.facts.origins.members(&bases).to_vec();
        while let Some(id) = pending.pop() {
            let origins = &mut self.facts.origins;
            if std::mem::replace(&mut origins.objects[id].exposed, true) {
                continue;
            }
            let owner = origins.owner(origins.objects[id].name);
            origins.exposed.entry(owner).or_default().push(id);
            self.facts.mark(Fact::Exposed(owner));
            self.facts.mark(Fact::Origin(id));
            self.facts.mark(Fact::Effects(owner));
            if let Some(array) = self.allocation_layout(id) {
                self.facts.dynamic_arrays = true;
                self.make_dynamic(array);
            }
            for i in 0..self.facts.origins.objects[id].slots.len() {
                let (key, slot) = self.facts.origins.objects[id].slots[i];
                let value = self.facts.values[slot];
                pending.extend_from_slice(self.facts.origins.members(&value.refs));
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
        bases: Refs,
        key: Selector,
        value: Value,
    ) {
        if value == Value::pending(Ty::BOTTOM) {
            return;
        }
        for i in 0..self.facts.origins.members(&bases).len() {
            let base = self.facts.origins.members(&bases)[i];
            self.store_named(base, key, value);
        }
        if bases.is_open() {
            self.store_unknown(owner, Scope::Exposed, key, value);
        }
    }

    fn store_named(&mut self, base: OriginId, key: Selector, value: Value) {
        let slot = self.facts.slot(base, key);
        let first = self.facts.values[slot] == Value::pending(Ty::BOTTOM);
        if !self.facts.write_slot(self.types, slot, value) {
            return;
        }
        if first {
            self.facts.mark(Fact::Origin(base));
            if let Some(owner) = self.facts.origins.outward(base) {
                self.facts.publish(owner, Target::Named(base), key, slot);
            }
        }
        if self.facts.origins.objects[base].exposed {
            self.expose(value.refs);
            self.observe_exposed_slot(key, value.ty);
        }
    }

    /// Keep a residual row even if it has no targets yet. Discovering an
    /// eligible object wakes this same body, including across a void call.
    pub(super) fn store_unknown(
        &mut self,
        owner: InstanceId,
        scope: Scope,
        key: Selector,
        value: Value,
    ) {
        let target = Target::Unknown(scope);
        let slot = self
            .facts
            .origins
            .effects
            .get(&owner)
            .and_then(|writes| {
                writes
                    .iter()
                    .find(|row| row.target == target && row.key == key)
            })
            .map(|row| row.slot)
            .unwrap_or_else(|| {
                let slot = self.facts.alloc(Ty::BOTTOM);
                self.facts.publish(owner, target, key, slot);
                slot
            });
        self.facts.write_slot(self.types, slot, value);
        self.expose(value.refs);
        // Every exposed object reads this same slot. Copying it onto each
        // formal would export the residual as a new named write at every edge.
        if scope == Scope::All {
            self.subscriptions.read(owner, Fact::Inventory(owner));
            let count = self.facts.origins.candidates(owner, scope).len();
            if count == self.facts.origins.candidates(owner, Scope::Exposed).len() {
                return;
            }
            for i in 0..count {
                let base = self.facts.origins.candidates(owner, scope)[i];
                self.expose(Refs::one(base));
            }
        }
    }
}
