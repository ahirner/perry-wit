use super::{
    Delivery, Execution, InstanceId, Reader,
    events::{Fact, KINDS, Point},
};
use crate::engine::types::materialize;
#[cfg(not(verus_keep_ghost))]
use core::marker::{Sized as CacheModel, Sized as Contents, Sized as Entries, Sized as Offers};

pub(super) trait Store: Contents {
    #[cfg_attr(verus_keep_ghost,verus_spec(ensures final(self).empty()))]
    fn discard(&mut self);
}

impl<K, V, H> Store for std::collections::HashMap<K, V, H> {
    fn discard(&mut self) {
        self.clear();
    }
}

pub(super) trait Cache: CacheModel {
    #[cfg_attr(verus_keep_ghost,verus_spec(ensures final(self).vacant()))]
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

pub(super) trait Notify: Offers {
    #[cfg_attr(verus_keep_ghost,verus_spec(ensures offers(*old(self),*final(self),seq![reader])))]
    fn insert(&mut self, reader: Reader);
}

pub(super) trait Readers: Entries {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.contents()))]
    fn items(&self) -> &[Reader];
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures registered(*old(self),*final(self),reader,out),
    ))]
    fn include(&mut self, reader: Reader) -> usize;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.contents()==seq![]))]
    fn empty() -> Self;
    #[cfg_attr(verus_keep_ghost,verus_spec(ensures final(self).contents()==seq![]))]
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
    #[cfg_attr(verus_keep_ghost,verus_spec(
        ensures awake(*old(self),*final(self),active),offers(*old(pending),*final(pending),old(self).readers.contents()),
            coherent(*old(cache),*final(cache),reading(active,old(self).readers.contents()) && old(self).projected==Some(evaluation)),
    ))]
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
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=readers.len(),readers@==old(self).readers.contents(),
                current==if reading(active,readers@.take(i as int)){active}else{None},
                offers(*old(pending),*pending,readers@.take(i as int)),
            decreases readers.len()-i,
        ))]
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
            proof! {assert(self.readers.contents() =~= seq![reader]);}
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==current(self.site(),owner)))]
    fn reader(&self, owner: InstanceId) -> Reader {
        match self.active_site {
            Some((active, Some(point))) if active == owner => point.reader(owner),
            _ => Reader::Body(owner),
        }
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires usize::BITS==64,
        ensures out.state()==old(self).dependency(fact),final(self).dependency(fact)==final(out).state(),
            assigned(*old(self),*final(self),fact),
    ))]
    pub(super) fn row(&mut self, fact: Fact) -> &mut Dependency<L> {
        let (kind, id) = fact.key();
        materialize(
            &mut self.rows[kind],
            id,
            #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.state()==empty()))]
            || -> Dependency<L> {
                Dependency {
                    readers: L::empty(),
                    recent: 0,
                    projected: None,
                    delivery: Delivery::Never,
                }
            },
        )
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(),project ==> !(fact is Writes),
        ensures added(*old(self),*final(self),fact,owner,project),out==old(self).dependency(fact).delivery,
    ))]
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
        let delivery = row.delivery;
        proof! {retained(*old(self),*self,fact);}
        delivery
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(),
        ensures marked(*old(self),*final(self),*old(pending),*final(pending),fact),
            crate::coverage::costed() && (fact is Writes || !old(self).watches(fact)) ==> final(self).memo()==old(self).memo(),
    ))]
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
        proof! {retained(*old(self),*self,fact);}
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(),
        ensures recorded(*old(self),*final(self),*old(pending),*final(pending),fact,execution),
    ))]
    pub(super) fn record<B: Notify>(&mut self, pending: &mut B, fact: Fact, execution: Execution) {
        if self.row(fact).delivery.include(execution) {
            proof! {assert(self.watches(fact)==old(self).watches(fact));}
            self.mark(pending, fact);
        }
    }
}
