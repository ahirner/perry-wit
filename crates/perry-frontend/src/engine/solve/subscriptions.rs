use super::{
    Delivery, InstanceId, Reader,
    events::{Fact, KINDS, Point},
    scheduling::{Marks, Pending},
};
use crate::engine::sorted::{List, include};
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as Contents;
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as CacheModel;
#[cfg(verus_keep_ghost)]
use {
    crate::{sorted::ordered, worklist::queued},
    vstd::prelude::*,
};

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

pub(super) trait Readers: List<Reader> {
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
    recent: u32,
    projected: u16,
    pub(super) delivery: Delivery,
}

impl<L: Readers> Dependency<L> {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(pending).ready(),
        ensures awake(*old(self),*final(self),active),sent(*old(pending),*final(pending),old(self).readers.contents()),
            coherent(*old(cache),*final(cache),reading(active,old(self).readers.contents()) && old(self).projected==evaluation),
    ))]
    fn wake<B: Marks, C: Cache>(
        &mut self,
        active: Option<Reader>,
        evaluation: u16,
        pending: &mut Pending<B>,
        cache: &mut C,
    ) {
        let mut current = None;
        let mut i = 0;
        let readers = self.readers.items();
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=readers.len(),readers@==old(self).readers.contents(),
                current==if reading(active,readers@.take(i as int)){active}else{None},
                sent(*old(pending),*pending,readers@.take(i as int)),
            decreases readers.len()-i,
        ))]
        while i < readers.len() {
            let reader = readers[i];
            pending.insert(reader);
            if active == Some(reader) {
                current = Some(reader);
            }
            proof! {
                let a=readers@.take(i as int);
                let b=readers@.take(i+1);
                assert(b =~= a.push(reader));
                assert(b.drop_last() =~= a);
                assert((old(pending).notices()+a).push(reader) =~= old(pending).notices()+b);
                a.lemma_push_to_set_commute(reader);
            }
            i += 1;
        }
        proof! {assert(readers@.take(i as int) =~= readers@);}
        self.readers.clear();
        if let Some(reader) = current {
            self.readers.insert_at(0, reader);
            proof! {assert(self.readers.contents() =~= seq![reader]);assert(self.readers.contents()[0]==reader);}
            // A later read in this evaluation precedes the queued revisit.
            if self.projected == evaluation {
                cache.clear();
            }
        }
    }
}

impl<L: Readers, C: Cache> Subscriptions<L, C> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).site()==None,final(self).active()==None,final(self).memo().vacant(),
            final(self).evaluation()==(old(self).evaluation()+1)%65536,
            forall |f:Fact| #[trigger] final(self).dependency(f)==old(self).dependency(f),
    ))]
    pub(super) fn finish_evaluation(&mut self) {
        self.cache.clear();
        // Reusing a number can only cause an extra invalidation.
        self.evaluation = self.evaluation.wrapping_add(1);
        self.active_site = None;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires self.site().is_some(),self.site().unwrap().0==reader,
        ensures self.active()==Some(current(self.site(),reader)),
    ))]
    pub(super) fn check_reader(&self, reader: InstanceId) {
        assert!(matches!(self.active_site,Some((owner,_)) if owner==reader));
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(),old(self).site().is_some(),old(self).site().unwrap().0==reader,
        ensures *out==old(self).memo(),*final(out)==final(self).memo(),
            old(self).replaced(*final(self)),
    ))]
    pub(super) fn read_cache(&mut self, reader: InstanceId) -> &mut C {
        self.check_reader(reader);
        &mut self.cache
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==current(self.site(),owner)))]
    fn reader(&self, owner: InstanceId) -> Reader {
        match self.active_site {
            Some((active, Some(Point::Invocation(call)))) if active == owner => {
                Reader::Callback(call)
            }
            _ => Reader::Body(owner),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires usize::BITS==64,
        ensures out==self.dependency(fact).delivery,
    ))]
    pub(super) fn delivery(&self, fact: Fact) -> Delivery {
        let (kind, id) = fact.key();
        match self.rows[kind].get(id) {
            Some(row) => row.delivery,
            None => Delivery::Never,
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
        let column = &mut self.rows[kind];
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant id<usize::MAX, kind<KINDS, forall|i:int| #[trigger] at(column@,i)==at(old(self).rows@[kind as int]@,i),
            decreases id+1-column.len(),
        ))]
        while column.len() <= id {
            proof_decl! { let ghost prev=column@; }
            column.push(Dependency {
                readers: L::empty(),
                recent: 0,
                projected: 0,
                delivery: Delivery::Never,
            });
            proof! {
                assert(column@.last().state()==empty());
                assert forall|i:int| #[trigger] at(column@,i)==at(old(self).rows@[kind as int]@,i) by {
                    assert(at(column@,i)==at(prev,i));
                }
            }
        }
        proof! {
            assert(at(column@,id as int)==old(self).dependency(fact));
            assert forall |g:Fact| g!=fact implies #[trigger] g.address()!=fact.address() &&
                at(column@,g.address().1)==at(old(self).rows@[kind as int]@,g.address().1) by {fact.unique(g);}
        }
        &mut column[id]
    }
}

impl<L: Readers, C: Cache> Subscriptions<L, C> {
    #[inline]
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(),
        ensures added(*old(self),*final(self),fact,reader,false),out==old(self).dependency(fact).delivery,
    ))]
    pub(super) fn read(&mut self, reader: InstanceId, fact: Fact) -> Delivery {
        self.subscribe(reader, fact, false)
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(),
        ensures added(*old(self),*final(self),fact,reader,true),out==old(self).dependency(fact).delivery,
    ))]
    pub(super) fn project(&mut self, reader: InstanceId, fact: Fact) -> Delivery {
        self.subscribe(reader, fact, true)
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(),
        ensures added(*old(self),*final(self),fact,owner,project),out==old(self).dependency(fact).delivery,
    ))]
    fn subscribe(&mut self, owner: InstanceId, fact: Fact, project: bool) -> Delivery {
        let reader = self.reader(owner);
        let evaluation = self.evaluation;
        let row = self.row(fact);
        proof! {assert(ordered(old(self).dependency(fact).readers));}
        let readers = &mut row.readers;
        let hint = row.recent as usize;
        proof! {
            if hint<readers.contents().len() && readers.contents()[hint as int]==reader {
                assert(readers.contents().to_set().contains(reader));
                assert(readers.contents().to_set().insert(reader) =~= readers.contents().to_set());
            }
        }
        if hint >= readers.items().len() || readers.items()[hint] != reader {
            let at = include(readers, reader);
            // Wakeups can remove or move the last reader. A hit always checks the ID.
            if at <= u32::MAX as usize {
                row.recent = at as u32;
            }
        }
        if project {
            row.projected = evaluation;
        }
        let delivery = row.delivery;
        proof! {retained(*old(self),*self,fact);}
        delivery
    }
}

impl<L: Readers, C: Cache> Subscriptions<L, C> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ready(),old(pending).ready(),
        ensures marked(*old(self),*final(self),*old(pending),*final(pending),fact),
    ))]
    pub(super) fn mark<B: Marks>(&mut self, pending: &mut Pending<B>, fact: Fact) {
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
        proof! {
            assert forall|g:Fact| g!=fact implies #[trigger] self.dependency(g)==old(self).dependency(g) by {
                fact.unique(g);
            }
            if id>=old(self).rows@[kind as int]@.len() {
                assert(old(self).dependency(fact)==empty());
                assert(old(pending).notices()+seq![] =~= old(pending).notices());
            }
            retained(*old(self),*self,fact);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires usize::BITS==64,
        ensures out==(self.dependency(fact).readers.len()>0),
    ))]
    pub(super) fn observed(&self, fact: Fact) -> bool {
        let (kind, id) = fact.key();
        match self.rows[kind].get(id) {
            Some(row) => !row.readers.items().is_empty(),
            None => false,
        }
    }
}
