use super::{
    Delivery, Execution, InstanceId, Provenance, Reader,
    events::{Fact, KINDS, Point},
};
use crate::engine::types::materialize;
use perry_mir::join::Monotone;

type Memo<V, H> = std::collections::HashMap<Provenance, V, H>;

pub(super) trait Notify {
    fn insert(&mut self, reader: Reader);
}

#[derive(Default)]
pub(super) struct Subscriptions<V, H> {
    pub(super) active_site: Option<(InstanceId, Option<Point>)>,
    pub(super) rows: [Vec<Dependency>; KINDS],
    pub(super) evaluation: u16,
    pub(super) changed: bool,
    pub(super) cache: Memo<V, H>,
}

pub(super) struct Dependency<R = Vec<Reader>> {
    pub(super) readers: R,
    pub(super) recent: usize,
    pub(super) projected: Option<u16>,
    pub(super) delivery: Delivery,
}

fn empty_dependency() -> Dependency {
    Dependency {
        readers: Vec::new(),
        recent: 0,
        projected: None,
        delivery: Delivery::Never,
    }
}

fn insert_reader(readers: &mut Vec<Reader>, reader: Reader) -> usize {
    match readers.binary_search_by_key(&reader.priority(), |r| r.priority()) {
        Ok(i) => i,
        Err(i) => {
            readers.insert(i, reader);
            i
        }
    }
}

impl<V, H> Subscriptions<V, H> {
    pub(super) fn finish_evaluation(&mut self) {
        self.cache.clear();
        // Reusing a number can only cause an extra invalidation.
        self.evaluation = self.evaluation.wrapping_add(1);
        self.active_site = None;
    }

    #[inline]
    pub(super) fn reader(&self, owner: InstanceId) -> Reader {
        match self.active_site {
            Some(site) if site.0 == owner => Reader::at(site),
            _ => Reader::Body(owner),
        }
    }

    #[inline]
    pub(super) fn subscribe(&mut self, owner: InstanceId, fact: Fact, project: bool) -> Delivery {
        let reader = self.reader(owner);
        let evaluation = self.evaluation;
        let (kind, id) = fact.key();
        let row = materialize(&mut self.rows[kind], id, empty_dependency);
        if row.recent >= row.readers.len() || row.readers[row.recent] != reader {
            row.recent = insert_reader(&mut row.readers, reader);
        }
        if project {
            row.projected = Some(evaluation);
        }
        row.delivery
    }

    pub(super) fn announce<B: Notify>(
        &mut self,
        pending: &mut B,
        fact: Fact,
        phase: Option<Execution>,
    ) {
        let active = self.active_site.map(Reader::at);
        let (kind, id) = fact.key();
        let entries = &mut self.rows[kind];
        let row = match phase {
            Some(execution) => {
                let row = materialize(entries, id, empty_dependency);
                if !row.delivery.advance(execution.delivery()) {
                    return;
                }
                Some(row)
            }
            None => entries.get_mut(id),
        };
        if cfg!(any(test, debug_assertions)) {
            self.changed = true;
        }
        if let Some(row) = row {
            let mut current = None;
            let readers = row.readers.as_slice();
            for &reader in readers {
                pending.insert(reader);
                if active == Some(reader) {
                    current = Some(reader);
                }
            }
            row.readers.clear();
            if let Some(reader) = current {
                row.readers.push(reader);
                // A later read in this evaluation precedes the queued revisit.
                if row.projected == Some(self.evaluation) {
                    self.cache.clear();
                }
            }
        }
    }
}
