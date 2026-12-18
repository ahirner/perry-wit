use super::{
    Delivery, Execution, InstanceId, Reader,
    events::{Fact, KINDS, Point},
};
use crate::engine::types::materialize;

pub(super) trait Store {
    fn discard(&mut self);
}

impl<K, V, H> Store for std::collections::HashMap<K, V, H> {
    fn discard(&mut self) {
        self.clear();
    }
}

pub(super) trait Cache {
    fn clear(&mut self);
}

#[derive(Default)]
pub(super) struct Memo<S, K, V> {
    pub(super) shapes: S,
    pub(super) properties: K,
    pub(super) projections: V,
}

impl<S: Store, K: Store, V: Store> Cache for Memo<S, K, V> {
    fn clear(&mut self) {
        self.shapes.discard();
        self.properties.discard();
        self.projections.discard();
    }
}

pub(super) trait Notify {
    fn insert(&mut self, reader: Reader);
}

pub(super) trait Readers: Sized {
    fn items(&self) -> &[Reader];
    fn include(&mut self, reader: Reader) -> usize;

    fn empty() -> Self;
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

impl<L: Readers> Dependency<L> {
    fn wake<B: Notify, C: Cache>(
        &mut self,
        active: Option<Reader>,
        evaluation: u16,
        pending: &mut B,
        cache: &mut C,
    ) {
        let mut current = None;
        let mut i = 0;
        let readers = self.readers.items();
        while i < readers.len() {
            let reader = readers[i];
            pending.insert(reader);
            if active == Some(reader) {
                current = Some(reader);
            }
            i += 1;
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
    pub(super) fn finish_evaluation(&mut self) {
        self.cache.clear();
        // Reusing a number can only cause an extra invalidation.
        self.evaluation = self.evaluation.wrapping_add(1);
        self.active_site = None;
    }

    fn reader(&self, owner: InstanceId) -> Reader {
        match self.active_site {
            Some((active, Some(point))) if active == owner => point.reader(owner),
            _ => Reader::Body(owner),
        }
    }

    #[inline]
    pub(super) fn row(&mut self, fact: Fact) -> &mut Dependency<L> {
        let (kind, id) = fact.key();
        materialize(&mut self.rows[kind], id, || -> Dependency<L> {
            Dependency {
                readers: L::empty(),
                recent: 0,
                projected: None,
                delivery: Delivery::Never,
            }
        })
    }

    #[inline]
    pub(super) fn subscribe(&mut self, owner: InstanceId, fact: Fact, project: bool) -> Delivery {
        let reader = self.reader(owner);
        let evaluation = self.evaluation;
        let row = self.row(fact);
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

    pub(super) fn mark<B: Notify>(&mut self, pending: &mut B, fact: Fact) {
        if cfg!(any(test, debug_assertions)) {
            self.changed = true;
        }
        let mut active = None;
        if let Some((owner, _)) = self.active_site {
            active = Some(self.reader(owner));
        }
        let (kind, id) = fact.key();
        if let Some(row) = self.rows[kind].get_mut(id) {
            row.wake(active, self.evaluation, pending, &mut self.cache);
        }
    }

    pub(super) fn record<B: Notify>(&mut self, pending: &mut B, fact: Fact, execution: Execution) {
        if self.row(fact).delivery.include(execution) {
            self.mark(pending, fact);
        }
    }
}
