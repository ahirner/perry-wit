use super::transfer::{Address, Batch, Contribution, Job, Row};
use super::walk::{Difference, Step};
use super::*;

type Context = (EdgeId, InventoryId);
type Demands = [Option<InventoryId>; 2];

#[derive(Default)]
pub(in crate::engine::solve::origins) struct Inventories {
    pub(super) index: IdxVec<OriginId, Demands>,
    pub(super) rows: IdxVec<InventoryId, Row<SparseKeys>>,
    pub(super) pending: Vec<Job>,
    pub(super) buffer: Vec<Contribution>,
    pub(super) connected: FxHashMap<Context, Members>,
    #[cfg(test)]
    pub(crate) contributions: usize,
    #[cfg(test)]
    pub(crate) origins_examined: usize,
    #[cfg(test)]
    pub(crate) words_examined: (usize, usize),
    #[cfg(test)]
    pub(crate) partitions: usize,
}

impl Inventories {
    pub(super) fn find(&self, address: Address) -> Option<InventoryId> {
        self.index.get(address.0)?[address.1 as usize]
    }

    pub(super) fn register(
        &mut self,
        address: Address,
        keys: Descriptors<SparseKeys>,
    ) -> InventoryId {
        let id = self.rows.push(Row::new(address, keys));
        let demands = self.index.slot_with(address.0, || [None, None]);
        demands[address.1 as usize] = Some(id);
        id
    }
}

impl Inventory {
    pub(super) fn includes(self, part: Part) -> bool {
        self == Self::Own || part != Part::Data
    }
}

impl Facts {
    fn offer_descriptor(&mut self, source: InventoryId, input: Input) {
        let graph = &mut self.origins.inventories;
        if graph.rows[source].admit(source, input, &mut graph.pending) {
            self.subscriptions
                .mark(&mut self.pending, Fact::Inventory(source));
        }
    }

    pub(super) fn propagate(&mut self, source: InventoryId, input: Input) {
        self.offer_descriptor(source, input);
        let mut batch = Batch {
            items: std::mem::take(&mut self.origins.inventories.buffer),
            reads: scan::Scan::new(),
        };
        while let Some((origin, delta)) = self.origins.inventories.pending.pop() {
            self.origins.inventories.rows[origin].contributions(delta, &mut batch);
            #[cfg(test)]
            {
                self.origins.inventories.contributions += batch.items.len();
            }
            for (target, key) in batch.items.drain(..) {
                self.offer_descriptor(target, Input::Descriptor(key));
            }
            batch.reads = scan::Scan::new();
        }
        self.origins.inventories.buffer = batch.items;
    }

    pub(in crate::engine::solve::origins) fn publish_property(
        &mut self,
        source: OriginId,
        part: Part,
        key: Property,
    ) {
        for kind in [Inventory::Own, Inventory::Accessors] {
            if kind.includes(part)
                && let Some(id) = self.origins.inventories.find((source, kind))
            {
                self.propagate(id, Input::Descriptor((part, key)));
            }
        }
    }
}

impl Solver<'_, '_> {
    pub(in crate::engine::solve::origins) fn connect_demands(
        &mut self,
        edge: EdgeId,
        target: OriginId,
        bases: Provenance,
    ) {
        let Some(&demands) = self.facts.origins.inventories.index.get(target) else {
            return;
        };
        for id in demands.into_iter().flatten() {
            let reader = self.facts.origins.edges[edge].caller;
            let kind = self.facts.origins.inventories.rows[id].kind;
            let (current, unknown) = self.inventory_sources(reader, bases, kind);
            if let Some(key) = unknown {
                self.facts.propagate(id, Input::Descriptor(key));
            }
            let prior = self
                .facts
                .origins
                .inventories
                .connected
                .insert((edge, id), current)
                .unwrap_or(Members::Empty);
            self.attach_sources(id, kind, Difference { current, prior });
        }
    }

    fn attach_sources(&mut self, target: InventoryId, kind: Inventory, delta: Difference) {
        #[cfg(test)]
        {
            self.facts.origins.inventories.partitions += 1;
        }
        match delta.partition(&self.facts.origins.sets) {
            Step::Done => return,
            Step::Split(left, right) => {
                self.attach_sources(target, kind, left);
                self.attach_sources(target, kind, right);
                return;
            }
            Step::Scan => {}
        }
        let mut ids = delta.current.walk();
        let mut prior = delta.prior.walk();
        while let Some(source) = ids.addition(&mut prior, &self.facts.origins.sets) {
            #[cfg(test)]
            {
                self.facts.origins.inventories.origins_examined += 1;
            }
            let id = self.request_inventory(source, kind);
            self.facts.propagate(id, Input::Inspection(target));
        }
        #[cfg(test)]
        {
            let counts = &mut self.facts.origins.inventories.words_examined;
            counts.0 += ids.probes;
            counts.1 += prior.probes;
        }
    }
}
