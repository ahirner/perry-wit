use super::{InventoryId, Key, log::Log};
use crate::engine::solve::{Worklist, events::Fact, facts::Subscriptions};
use crate::engine::types::IdxVec;

#[derive(Default)]
pub(super) struct Row {
    pub(super) keys: Log<Key>,
    /// The keys as another frame names them. An argument has no name there.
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
            let exported = (key.0, key.1.unresolved());
            if row.exports.insert(exported) {
                self.jobs.push((target, exported));
            }
        }
    }

    pub(super) fn publish(
        &mut self,
        source: InventoryId,
        key: Key,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        self.offer(source, key, readers, ready);
        while let Some((source, key)) = self.jobs.pop() {
            for i in 0..self.rows[source].consumers.len() {
                let target = self.rows[source].consumers.read(i);
                self.offer(target, key, readers, ready);
            }
        }
    }

    /// Keys exported during the replay reach the new consumer as jobs.
    pub(super) fn subscribe(
        &mut self,
        source: InventoryId,
        target: InventoryId,
        readers: &mut Subscriptions,
        ready: &mut Worklist,
    ) {
        if self.rows[source].consumers.insert(target) {
            for i in 0..self.rows[source].exports.len() {
                let key = self.rows[source].exports.read(i);
                self.publish(target, key, readers, ready);
            }
        }
    }
}
