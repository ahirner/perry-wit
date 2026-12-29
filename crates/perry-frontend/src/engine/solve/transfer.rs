use super::{
    HashMap, Idx, Reader, Slot,
    agenda::{Agenda, Dispatch},
    fact::{Datum, Fact},
    index::{Checks, Evidence, Index},
    property::{Provenance, Value},
    root::{Conversion, FramePlan},
};

use crate::engine::relation::Place;
use crate::engine::types::{Decision, InstanceId, Need, Site, Storage, Ty, TyKind, TypeTable};
use perry_mir::{Carrier, worklist::Worklist};
use pliron::r#type::TypeHandle;

#[cfg(test)]
use super::{
    member::Access,
    property::{Part, Property},
};

pub(super) struct Transfer {
    observing: usize,
    readers: HashMap<(u32, u32), Vec<Reader>>,
    index: Index,
    ready: Worklist<Reader>,
    #[cfg(test)]
    pub(super) offers: usize,
    #[cfg(test)]
    pub(super) probes: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.initial()))]
    fn default() -> Self {
        Self {
            observing: 0,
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
        ensures old(self).saturated(*final(self),*old(q),types),final(self).valid(types),final(q).size()==0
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
                    if (i.0.0 as usize) < self.observing && i.0.1 != u32::MAX {
                        self.ready.insert(Reader::Body(InstanceId(i.0.0)));
                    }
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),
        ensures old(self).observed(*final(self),slot,r,t,final(arms)@,out)
    ))]
    pub(super) fn observe(
        &mut self,
        slot: Slot,
        r: Reader,
        t: &TypeTable,
        arms: &mut Vec<Ty>,
    ) -> Evidence {
        let readers = self.readers.entry(slot.0).or_insert(Vec::new());
        if !readers.contains(&r) {
            readers.push(r);
        }
        self.index.collect(slot, t, arms)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t), old(checks).exact(old(self).index@,t),
        ensures final(self).valid(t), final(checks).exact(final(self).index@,t),
            out.0==crate::index::evidence(old(self).index.published(slot)),
            selected(final(self).index@,slot,t,need,free@,out.1,out.2),
            old(self).index@==final(self).index@,old(self).readers==final(self).readers,
            old(self).observing==final(self).observing,old(self).ready==final(self).ready
    ))]
    fn select(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        need: Need,
        free: &[bool],
        checks: &mut Checks,
    ) -> (Evidence, Decision, bool) {
        let value = self.index.collect(slot, t, &mut checks.arms);
        let mut d = t.decide(&checks.arms, need, free);
        proof_decl! { assert(t.decided(checks.arms@,need,free@,d)); }
        let kept = self.index.supports(slot, t, &d.storage.present, checks);
        if !kept {
            d = t.generalize(need, d);
        }
        (value, d, kept)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(d.types),d.ready(),forall |s| render.requires((s,)),
        ensures match out {
            Ok(v)=>old(self).handoff(*final(self),d,free@,layouts(render),v@) && v@.len()==d.frames.items@.len(),
            Err(e)=>exists |x| render.ensures((x,),Err(e)),
        }
    ))]
    pub(super) fn plan<E, F: FnMut(Carrier<Storage>) -> Result<TypeHandle, E>>(
        &mut self,
        d: &Dispatch<'_>,
        free: &[bool],
        mut render: F,
    ) -> Result<Vec<FramePlan>, E> {
        proof_decl! { let ghost lay=layouts(render); let ghost f=render; }
        let t = d.types;
        if d.frames.items.len() > self.observing {
            self.observing = d.frames.items.len();
        }
        let mut checks = Checks::new();
        let mut plans = Vec::with_capacity(d.frames.items.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            checks.exact(self.index@,t),render==f,old(self).handoff(*self,d,free@,lay,plans@),plans@.len()==i
        ))]
        for i in 0..d.frames.items.len() {
            let owner = InstanceId(i as u32);
            let summary = &d.code[d.frames.items[i].index()];
            let requests = &summary.requests;
            let mut registers = Vec::with_capacity(requests.len());
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                checks.exact(self.index@,t),render==f,old(self).handoff(*self,d,free@,lay,plans@),
                old(self).planned(owner,requests@.take(j as int),t,free@,lay,registers@),registers@.len()==j
            ))]
            for j in 0..requests.len() {
                let at = owner.local(j as u32);
                let req = requests[j];
                let need = if req == Ty::OPEN {
                    Need::Store
                } else {
                    Need::Guest(req)
                };
                let (_, decision, _kept) = self.select(at, t, need, free, &mut checks);
                proof_decl! {
                    assert(self.covers_writes(at,t,decision.storage.present));
                }
                let site = Site {
                    storage: render(decision.storage)?,
                    access: decision.access,
                };
                proof_decl! { assert(chooses(self.index@,at,t,need,free@,lay,site,_kept)); }
                registers.push(site);
            }
            let contract = summary.contract;
            let slot = owner.resolve(Place::Result);
            let need = match contract {
                Some(c) => Need::Wit(c.result),
                None => Need::Store,
            };

            let (value, result, kept) = self.select(slot, t, need, free, &mut checks);
            proof_decl! {
                assert(self.covers_writes(slot,t,result.storage.present));
            }
            let result = Site {
                storage: render(result.storage)?,
                access: result.access,
            };
            proof_decl! { assert(chooses(self.index@,slot,t,need,free@,lay,result,kept)); }
            let boundary = match contract {
                None => None,
                Some(c) => {
                    let same = match (t.kind(c.result), value) {
                        (TyKind::Array(element), Evidence::One(v)) if v.ty == c.result => {
                            let elements =
                                self.index.collect(owner.elements(), t, &mut checks.arms);
                            matches!(v.origin, Provenance::Object(_))
                                && matches!(elements,Evidence::One(e) if e.ty==element)
                        }
                        (TyKind::Array(_), _) => false,
                        (_, Evidence::One(v)) => v.ty == c.result,
                        _ => false,
                    };
                    Some((
                        c.params,
                        if kept && same {
                            Conversion::Identity
                        } else {
                            Conversion::Adapt
                        },
                    ))
                }
            };
            plans.push(FramePlan {
                registers,
                result,
                boundary,
            });
            proof_decl! {assert(old(self).delivered(i as int,d,free@,lay,plans@[i as int]));}
        }
        Ok(plans)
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
