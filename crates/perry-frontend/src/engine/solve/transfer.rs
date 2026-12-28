use super::{
    HashMap, Reader, Slot,
    agenda::Agenda,
    fact::{Datum, Fact},
    index::Index,
    property::{Provenance, Value},
    root::{Contract, Conversion, ExportRoot},
};

use crate::engine::relation::Place;
use crate::engine::types::{Decision, InstanceId, Need, Ty, TyKind, TypeTable};
use perry_mir::worklist::Worklist;

#[cfg(test)]
use super::{
    member::Access,
    property::{Part, Property},
};

pub(super) struct Transfer {
    readers: HashMap<(u32, u32), Vec<Reader>>,
    index: Index,
    ready: Worklist<Reader>,
    #[cfg(test)]
    pub(super) offers: usize,
    #[cfg(test)]
    pub(super) probes: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Evidence {
    Pending,
    One(Value),
    Mixed,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.initial()))]
    fn default() -> Self {
        Self {
            readers: HashMap::default(),
            index: Index::empty(),
            ready: Worklist::default(),
            #[cfg(test)]
            offers: 0,
            #[cfg(test)]
            probes: 0,
        }
    }
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).start(types),
        ensures old(self).saturated(*final(self),*old(q),types),final(self).available(types),final(q).size()==0
    ))]
    pub(super) fn finish(&mut self, q: &mut Agenda, types: &TypeTable) {
        proof_decl! {
            let ghost start=old(self).facts().union(old(q)@);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.valid(types),frontier(types,start,self.facts(),q@),old(self).informs(*self),old(self).cost(*self,old(q).size(),q.size(),types),
            decreases usize::MAX-self.index@.len(),q.size()
        ))]
        while let Some(a) = q.take() {
            proof_decl! {
                let ghost h=*self;
                let ghost tail=*q;
            }
            #[cfg(test)]
            if matches!(a, Fact::Publish(_, Datum::Value(_)) | Fact::Declare(..)) {
                self.offers += 1;
            }
            if let Some(_visited) = self.index.record(a, q, types) {
                #[cfg(test)]
                if matches!(a, Fact::Site(_)) {
                    self.probes += _visited;
                }
                if let Fact::Publish(i, _) | Fact::Declare(i, ..) = a {
                    if let Some(readers) = self.readers.get(&i.0) {
                        notify(&mut self.ready, readers);
                    }
                }
                proof_decl! { assert(self.index@.drop_last() =~= h.index@); }
            }
            proof_decl! {
                assert(self.facts() =~= h.facts().insert(a));
                assert(h.informs(*self));
                advance(types,start,h.facts(),a,tail@,q@);
            }
        }
        proof_decl! {crate::fact::finish(types,old(self).facts(),old(q)@,self.facts());}
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).can_take(),ensures old(self).scheduled(*final(self),out)))]
    pub(super) fn take(&mut self) -> Option<Reader> {
        self.ready.take()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).indexed(),ensures old(self).observed(*final(self),slot,r,out)))]
    pub(super) fn observe(&mut self, slot: Slot, r: Reader) -> Evidence {
        let readers = self.readers.entry(slot.0).or_insert(Vec::new());
        if !readers.contains(&r) {
            readers.push(r);
        }
        match self.index.singleton(slot) {
            (0, _) => Evidence::Pending,
            (_, Some(Fact::Publish(_, Datum::Value(v)))) => Evidence::One(v),
            _ => Evidence::Mixed,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),
        ensures old(self).index@==final(self).index@, final(self).valid(t),old(self).readers==final(self).readers,old(self).ready==final(self).ready,
            old(self).chooses(i,t,need,free@,out)
    ))]
    fn select(
        &mut self,
        i: Slot,
        t: &TypeTable,
        need: Need,
        free: &[bool],
        arms: &mut Vec<Ty>,
    ) -> Decision {
        self.index.collect(i, t, arms);
        let result = t.decide(arms, need, free);
        proof_decl! { assert(t.decided(arms@,need,free@,result)); }
        result
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).available(t),contracts@.len()<=u32::MAX+1,
        ensures old(self).handoff(*final(self),contracts@,t,free@,out@)
    ))]
    pub(super) fn exports(
        &mut self,
        contracts: &[Option<Contract>],
        t: &TypeTable,
        free: &[bool],
    ) -> Vec<ExportRoot> {
        let mut arms = Vec::new();
        let mut roots = Vec::with_capacity(contracts.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            old(self).handoff(*self,contracts@.take(i as int),t,free@,roots@),roots@.len()==i
        ))]
        for i in 0..contracts.len() {
            let owner = InstanceId(i as u32);
            let slot = owner.resolve(Place::Result);
            let need = match contracts[i] {
                Some(c) => Need::Wit(c.result),
                None => Need::Store,
            };
            let result = self.select(slot, t, need, free, &mut arms);
            let boundary = match contracts[i] {
                None => None,
                Some(c) => {
                    let r = Reader::Body(owner);
                    let value = self.observe(slot, r);
                    let same = match (t.kind(c.result), value) {
                        (TyKind::Array(element), Evidence::One(v)) => {
                            let elements = self.observe(owner.elements(), r);
                            v.ty == c.result
                                && matches!(v.origin, Provenance::Object(_))
                                && matches!(elements,Evidence::One(e) if e.ty==element)
                        }
                        (TyKind::Array(_), _) => false,
                        (_, Evidence::One(v)) => v.ty == c.result,
                        _ => false,
                    };
                    Some((
                        c.params,
                        if same {
                            Conversion::Identity
                        } else {
                            Conversion::Adapt
                        },
                    ))
                }
            };
            roots.push(ExportRoot { result, boundary });
            proof_decl! {assert(old(self).delivered(*self,i as int,contracts@[i as int],t,free@,roots@[i as int]));}
        }
        roots
    }

    #[cfg(test)]
    pub(super) fn values(&self, slot: Slot) -> impl Iterator<Item = Value> + '_ {
        self.index.column(slot, 0).filter_map(|f| match f {
            Fact::Publish(_, Datum::Value(v)) => Some(v),
            _ => None,
        })
    }

    #[cfg(test)]
    pub(super) fn descriptors(&self, slot: Slot) -> Vec<(Part, Property)> {
        self.index
            .column(slot, 2)
            .filter_map(|f| match f {
                Fact::Declare(_, p, k) => Some((p, k)),
                _ => None,
            })
            .collect()
    }
    #[cfg(test)]
    pub(super) fn accesses(&self) -> impl Iterator<Item = Access> + '_ {
        self.index.accesses()
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures old(ready)@<=final(ready)@,old(ready).sound()==>final(ready).sound(),forall |r:Reader| #[trigger] readers@.contains(r)==>final(ready)@.contains(r)))]
fn notify(ready: &mut Worklist<Reader>, readers: &[Reader]) {
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(ready)@<=ready@,old(ready).sound()==>ready.sound(),forall |j:int| 0<=j<i ==> ready@.contains(#[trigger] readers@[j])))]
    for i in 0..readers.len() {
        ready.insert(readers[i]);
    }
}
