use super::{
    Delivery, Execution, HashMap, InstanceId, Provenance, Reader, Worklist,
    events::{Fact, KINDS, Point},
    origins::ShapeReads,
};
use crate::engine::types::materialize;
use perry_mir::join::Monotone;

#[derive(Default)]
pub(super) struct Subscriptions {
    pub(super) active_site: Option<(InstanceId, Option<Point>)>,
    pub(super) rows: [Vec<Dependency>; KINDS],
    pub(super) evaluation: u16,
    pub(super) changed: bool,
    pub(super) cache: HashMap<Provenance, ShapeReads>,
}

pub(super) struct Dependency {
    pub(super) readers: Vec<Reader>,
    pub(super) recent: usize,
    pub(super) projected: Option<u16>,
    pub(super) delivery: Delivery,
}

#[cfg_attr(verus_keep_ghost, verus_spec(row => ensures row.readers@ == Seq::<Reader>::empty(), row.projected.is_none(), row.delivery == Delivery::Never))]
fn empty_dependency() -> Dependency {
    Dependency {
        readers: Vec::new(),
        recent: 0,
        projected: None,
        delivery: Delivery::Never,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(i => requires kept(old(readers)@), ensures inserted(old(readers)@, final(readers)@, reader, i)))]
fn insert_reader(readers: &mut Vec<Reader>, reader: Reader) -> usize {
    match readers.binary_search(&reader) {
        Ok(i) => i,
        Err(i) => {
            readers.insert(i, reader);
            i
        }
    }
}

impl Subscriptions {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures old(self).finished(*final(self))))]
    pub(super) fn finish_evaluation(&mut self) {
        self.cache.clear();
        // Reusing a number can only cause an extra invalidation.
        self.evaluation = self.evaluation.wrapping_add(1);
        self.active_site = None;
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.current(owner)))]
    pub(super) fn reader(&self, owner: InstanceId) -> Reader {
        match self.active_site {
            Some(site) if site.0 == owner => Reader::at(site),
            _ => Reader::Body(owner),
        }
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).ready(), ensures old(self).subscribed(*final(self), owner, fact, project, out)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).ready(), ensures old(self).announced(*final(self), fact, phase, old(pending)@, final(pending)@, out)))]
    pub(super) fn announce(
        &mut self,
        pending: &mut Worklist,
        fact: Fact,
        phase: Option<Execution>,
    ) -> bool {
        let active = self.active_site.map(Reader::at);
        let (kind, id) = fact.key();
        let entries = &mut self.rows[kind];
        let row = match phase {
            Some(execution) => {
                let row = materialize(entries, id, empty_dependency);
                if !row.delivery.advance(execution.delivery()) {
                    return false;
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
            #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant pending@ =~= old(pending)@.union(readers@.take(it.index@).to_set()), current == retained(active, readers@.take(it.index@).to_set())))]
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
        true
    }
}
