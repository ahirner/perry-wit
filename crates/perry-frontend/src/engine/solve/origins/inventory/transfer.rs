use super::{InventoryId, log::Log};
use crate::engine::solve::property::{Part, Property, Value};
use crate::engine::solve::{Worklist, events::Fact, facts::Subscriptions};
use crate::engine::types::IdxVec;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Key {
    Descriptor(Part, Property),
    Value(Value),
}

impl Key {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns exported(self)))]
    fn project(self) -> Self {
        match self {
            Self::Descriptor(part, key) => Self::Descriptor(part, key.unresolved()),
            Self::Value(_) => self,
        }
    }
}

#[derive(Default)]
pub(super) struct Row {
    pub(super) keys: Log<Key>,
    exports: Log<Key>,
    consumers: Log<InventoryId>,
}

#[derive(Default)]
pub(crate) struct Transfer {
    pub(super) rows: IdxVec<InventoryId, Row>,
    jobs: Vec<(InventoryId, Key)>,
    #[cfg(test)]
    pub(crate) offers: usize,
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).accepts(target), old(readers).ready(), ensures old(self).offered(*final(self), target, key), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    fn offer(
        &mut self,
        target: InventoryId,
        key: Key,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        #[cfg(test)]
        {
            self.offers += 1;
        }
        let row = &mut self.rows[target];
        if row.keys.insert(key) {
            readers.announce(ready, Fact::Inventory(target), None);
            let exported = key.project();
            if row.exports.insert(exported) {
                self.jobs.push((target, exported));
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).settled(source), old(readers).ready(), ensures old(self).published(*final(self), source, key), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    pub(super) fn publish(
        &mut self,
        source: InventoryId,
        key: Key,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        self.offer(source, key, readers, ready);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).draining(*self, source, key), old(self).informs(*old(readers), old(ready)@, *self, *readers, ready@), decreases self.slack()))]
        while let Some((from, export)) = self.jobs.pop() {
            proof_decl! { let ghost popped = *self; }
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant popped.serving(*self, from, export, i as int), old(self).informs(*old(readers), old(ready)@, *self, *readers, ready@)))]
            for i in 0..self.rows[from].consumers.len() {
                let target = self.rows[from].consumers.read(i);
                self.offer(target, export, readers, ready);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).settled(source), old(self).settled(target), old(readers).ready(), ensures old(self).attached(*final(self), source, target), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    pub(super) fn subscribe(
        &mut self,
        source: InventoryId,
        target: InventoryId,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        if self.rows[source].consumers.insert(target) {
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant old(self).replaying(*self, source, target, i as int), old(self).informs(*old(readers), old(ready)@, *self, *readers, ready@)))]
            for i in 0..self.rows[source].exports.len() {
                let key = self.rows[source].exports.read(i);
                self.publish(target, key, readers, ready);
            }
        }
    }
}

use crate::engine::relation::{Action, Binding};
impl Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).stable(), old(self).settled(source), old(readers).ready(), ensures old(self).change(*final(self), None, Some((source,Key::Value(value)))), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    pub(super) fn seed(
        &mut self,
        source: InventoryId,
        value: Value,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        self.publish(source, Key::Value(value), readers, ready);
        proof_decl! { closure(*old(self), *self, None, Some((source,Key::Value(value)))); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires old(self).bound(binding.env()), old(readers).ready(), ensures old(self).applied(*final(self), binding.env(), action, ok), old(self).informs(*old(readers), old(ready)@, *final(self), *final(readers), final(ready)@)))]
    #[must_use]
    pub(super) fn apply_summary(
        &mut self,
        binding: &Binding<'_, InventoryId>,
        action: Action,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) -> bool {
        let Some(flow) = binding.apply_summary(action) else {
            return false;
        };
        proof_decl! { assert(requires_flow(action,binding.env(),flow.source,flow.target)); }
        self.subscribe(flow.source, flow.target, readers, ready);
        proof_decl! { closure(*old(self), *self, Some((flow.source,flow.target)), None); }
        true
    }
}
