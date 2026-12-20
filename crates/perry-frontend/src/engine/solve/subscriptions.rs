use super::{
    Delivery, Execution, InstanceId, Reader,
    events::{Fact, KINDS, Point},
};
use crate::engine::types::materialize;
#[cfg(not(verus_keep_ghost))]
use core::marker::{Sized as CacheModel, Sized as ReaderSequence};
use perry_mir::join::Monotone;

pub(super) trait Cache: CacheModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).vacant()))]
    fn clear(&mut self);
}

impl<K, V, H> Cache for std::collections::HashMap<K, V, H> {
    fn clear(&mut self) {
        std::collections::HashMap::clear(self);
    }
}

#[derive(Default)]
pub(super) struct Memo<S, K, V> {
    pub(super) shapes: S,
    pub(super) properties: K,
    pub(super) projections: V,
}

impl<S: Cache, K: Cache, V: Cache> Cache for Memo<S, K, V> {
    fn clear(&mut self) {
        self.shapes.clear();
        self.properties.clear();
        self.projections.clear();
    }
}

pub(super) trait Notify: ReaderSequence {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures offers(*old(self), *final(self), seq![reader])))]
    fn insert(&mut self, reader: Reader);
}

pub(super) trait Readers: ReaderSequence {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == self.sequence()))]
    fn items(&self) -> &[Reader];
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures registered(*old(self), *final(self), reader, out)))]
    fn include(&mut self, reader: Reader) -> usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.sequence() == seq![]))]
    fn empty() -> Self;
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).sequence() == seq![]))]
    fn clear(&mut self);
}

#[derive(Default)]
pub(super) struct Subscriptions<L, C> {
    pub(super) active_site: Option<(InstanceId, Option<Point>)>,
    pub(super) rows: [Vec<Dependency<L>>; KINDS],
    evaluation: u16,
    pub(super) changed: bool,
    pub(super) cache: C,
}

pub(super) struct Dependency<L> {
    pub(super) readers: L,
    recent: u16,
    projected: Option<u16>,
    pub(super) delivery: Delivery,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.state() == empty()))]
fn empty_dependency<L: Readers>() -> Dependency<L> {
    Dependency {
        readers: L::empty(),
        recent: 0,
        projected: None,
        delivery: Delivery::Never,
    }
}

impl<L: Readers> Dependency<L> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures old(self).state().notified(final(self).state(), active, *old(pending), *final(pending)),
            final(self).delivery == old(self).delivery,
            coherent(*old(cache), *final(cache), reading(active, old(self).readers.sequence()) && old(self).projected == Some(evaluation)),
    ))]
    fn wake<B: Notify, C: Cache>(
        &mut self,
        active: Option<Reader>,
        evaluation: u16,
        pending: &mut B,
        cache: &mut C,
    ) {
        let mut current = None;
        let readers = self.readers.items();
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant current == if reading(active, readers@.take(it.index@)) { active } else { None },
                offers(*old(pending), *pending, readers@.take(it.index@)),
        ))]
        for &reader in readers {
            pending.insert(reader);
            if active == Some(reader) {
                current = Some(reader);
            }
        }
        self.readers.clear();
        if let Some(reader) = current {
            self.readers.include(reader);
            // A later read in this evaluation precedes the queued revisit.
            if self.projected == Some(evaluation) {
                cache.clear();
            }
        }
    }
}

impl<L: Readers, C: Cache> Subscriptions<L, C> {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures old(self).finished(*final(self))))]
    pub(super) fn finish_evaluation(&mut self) {
        self.cache.clear();
        // Reusing a number can only cause an extra invalidation.
        self.evaluation = self.evaluation.wrapping_add(1);
        self.active_site = None;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns current(self.site(), owner)))]
    fn reader(&self, owner: InstanceId) -> Reader {
        match self.active_site {
            Some((active, Some(point))) if active == owner => point.reader(owner),
            _ => Reader::Body(owner),
        }
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).ready(), project ==> !(fact is Writes),
        ensures added(*old(self), *final(self), fact, owner, project), out == old(self).dependency(fact).delivery,
    ))]
    pub(super) fn subscribe(&mut self, owner: InstanceId, fact: Fact, project: bool) -> Delivery {
        let reader = self.reader(owner);
        let evaluation = self.evaluation;
        let (kind, id) = fact.key();
        let row = materialize(&mut self.rows[kind], id, empty_dependency);
        let readers = &mut row.readers;
        let hint = row.recent as usize;
        if readers.items().get(hint) != Some(&reader) {
            let at = readers.include(reader);
            // Wakeups can remove or move the last reader. A hit always checks the ID.
            if at <= u16::MAX as usize {
                row.recent = at as u16;
            }
        }
        if project {
            row.projected = Some(evaluation);
        }
        row.delivery
    }

    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(),
        ensures announced(*old(self), *final(self), *old(pending), *final(pending), fact, phase),
    ))]
    pub(super) fn announce<B: Notify>(
        &mut self,
        pending: &mut B,
        fact: Fact,
        phase: Option<Execution>,
    ) {
        let mut active = None;
        if let Some((owner, _)) = self.active_site {
            active = Some(self.reader(owner));
        }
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
            row.wake(active, self.evaluation, pending, &mut self.cache);
        }
    }
}
