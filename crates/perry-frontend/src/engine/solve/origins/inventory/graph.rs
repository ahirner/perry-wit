use super::transfer::{Drain, Job};
use super::walk::{Difference, Step};
use super::*;
use perry_mir::worklist::{Reads, Worklist};

type Context = (EdgeId, InventoryId);
type Demands = [Option<InventoryId>; 2];

#[derive(Default)]
pub(in crate::engine::solve::origins) struct Inventories {
    index: IdxVec<OriginId, Demands>,
    pub(super) rows: IdxVec<InventoryId, Row>,
    pub(super) pending: Worklist<Job>,
    connected: FxHashMap<Context, (Members, bool)>,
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
    pub(in crate::engine::solve::origins) fn has_demands(&self, source: OriginId) -> bool {
        self.index
            .get(source)
            .is_some_and(|demands| demands[0].is_some() || demands[1].is_some())
    }

    fn registered(
        &self,
        source: OriginId,
    ) -> impl Iterator<Item = (Inventory, InventoryId)> + use<> {
        let demands = self.index.get(source).copied().unwrap_or_default();
        [Inventory::Own, Inventory::Accessors]
            .into_iter()
            .filter_map(move |kind| Some((kind, demands[kind as usize]?)))
    }

    pub(super) fn register(&mut self, source: OriginId, kind: Inventory) -> (InventoryId, bool) {
        let entry = &mut self.index.slot(source)[kind as usize];
        let fresh = entry.is_none();
        let id = *entry.get_or_insert_with(|| self.rows.push(Row::default()));
        (id, fresh)
    }
}

impl Inventory {
    pub(super) fn includes(self, part: Part) -> bool {
        self == Self::Own || part != Part::Data
    }
}

impl Facts {
    pub(super) fn propagate(&mut self, source: InventoryId, input: Input) {
        let graph = &mut self.origins.inventories;
        Drain {
            rows: graph.rows.as_mut_slice(),
            jobs: &mut graph.pending,
            readers: &mut self.subscriptions,
            reads: Reads::EMPTY,
            ready: &mut self.pending,
            #[cfg(test)]
            contributions: &mut graph.contributions,
        }
        .propagate((source, input));
        #[cfg(test)]
        {
            graph.contributions -= 1; // Exclude the external submission.
        }
    }

    pub(in crate::engine::solve::origins) fn publish_property(
        &mut self,
        source: OriginId,
        part: Part,
        key: Property,
    ) {
        for (kind, id) in self.origins.inventories.registered(source) {
            if kind.includes(part) {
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
        for (kind, id) in self.facts.origins.inventories.registered(target) {
            let reader = self.facts.origins.edges[edge].caller;
            let (current, unknown) = self.inventory_sources(reader, bases, kind);
            if let Some(&(prior, propagated_unknown)) =
                self.facts.origins.inventories.connected.get(&(edge, id))
                && prior == current
                && (unknown.is_none() || propagated_unknown)
            {
                continue;
            }
            let entry = self
                .facts
                .origins
                .inventories
                .connected
                .entry((edge, id))
                .or_insert((Members::Empty, false));
            let (prior, propagated_unknown) = *entry;
            let send_unknown = if unknown.is_some() && !propagated_unknown {
                entry.1 = true;
                unknown
            } else {
                None
            };
            let delta = (prior != current).then(|| {
                entry.0 = current;
                Difference { current, prior }
            });
            if let Some(key) = send_unknown {
                self.facts.propagate(id, Input::Descriptor(key));
            }
            if let Some(delta) = delta {
                self.attach_sources(id, kind, delta);
            }
        }
    }

    fn attach_sources(&mut self, target: InventoryId, kind: Inventory, delta: Difference) {
        #[cfg(test)]
        {
            self.facts.origins.inventories.partitions += 1;
        }
        match delta.partition(&self.facts.origins.sets) {
            Step::Done => return,
            Step::Split(halves) => {
                for half in halves {
                    self.attach_sources(target, kind, half);
                }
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
