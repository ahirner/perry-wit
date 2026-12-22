use super::{
    Delivery, Execution, InstanceId, Provenance, Reader,
    events::{Fact, KINDS, Point},
};
use crate::engine::types::materialize;
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as ReaderSequence;
use perry_mir::join::Monotone;

type Memo<V, H> = std::collections::HashMap<Provenance, V, H>;

pub(super) trait Notify: ReaderSequence {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures offers(*old(self), *final(self), seq![reader])))]
    fn insert(&mut self, reader: Reader);
}

#[derive(Default)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(H))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.readers@ == seq![], out.recent == 0, out.projected == None, out.delivery == Delivery::Never))]
fn empty_dependency() -> Dependency {
    Dependency {
        readers: Vec::new(),
        recent: 0,
        projected: None,
        delivery: Delivery::Never,
    }
}

#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true), verus_spec(i => requires ordered(old(readers)@), ensures inserted(old(readers)@, final(readers)@, reader, i)))]
fn insert_reader(readers: &mut Vec<Reader>, reader: Reader) -> usize {
    let (mut lo, mut hi) = (0, readers.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant partitioned(readers@, reader, lo as int, hi as int), decreases hi - lo))]
    while lo < hi {
        proof! { reveal(ordered); }
        let mid = lo + (hi - lo) / 2;
        let priority = readers[mid].priority();
        if priority < reader.priority() {
            lo = mid + 1;
        } else if priority > reader.priority() {
            hi = mid;
        } else {
            return mid;
        }
    }
    proof! { place(readers@, reader, lo as int); }
    readers.insert(lo, reader);
    lo
}

impl<V, H> Subscriptions<V, H> {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures old(self).finished(*final(self))))]
    pub(super) fn finish_evaluation(&mut self) {
        self.cache.clear();
        // Reusing a number can only cause an extra invalidation.
        self.evaluation = self.evaluation.wrapping_add(1);
        self.active_site = None;
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns current(self.active_site, owner)))]
    pub(super) fn reader(&self, owner: InstanceId) -> Reader {
        match self.active_site {
            Some(site) if site.0 == owner => Reader::at(site),
            _ => Reader::Body(owner),
        }
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).ready(), project ==> !(fact is Writes), ensures added(*old(self), *final(self), fact, owner, project, out)))]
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

    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true), verifier::spinoff_prover, verus_spec(requires old(self).ready(), ensures announced(*old(self), *final(self), *old(pending), *final(pending), fact, phase)))]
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
            #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant current == retained(active, readers@.take(it.index@)), offers(*old(pending), *pending, readers@.take(it.index@))))]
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
