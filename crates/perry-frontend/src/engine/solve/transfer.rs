use super::{
    HashMap, Idx, Slot,
    agenda::{Agenda, Dispatch},
    fact::{Datum, Fact},
    index::{Evidence, Index, Query},
    property::{Provenance, Value},
    root::{Conversion, FramePlan},
};
use crate::engine::types::Aggregate;

use super::InstanceId;
use crate::engine::construction::Interner;
use crate::engine::relation::Place;
use crate::engine::types::{Need, Ty, TyKind, TypeTable};
use perry_mir::worklist::Worklist;

#[cfg(test)]
use super::{
    member::Access,
    property::{Part, Property},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct Reader(pub(super) InstanceId, pub(super) usize);

pub(super) struct Transfer {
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
        let index = Index::empty();
        proof_decl! {assert(index@ =~= Seq::<Fact>::empty());}
        Self {
            readers: HashMap::default(),
            index,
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
        ensures old(self).saturated(*final(self),*old(q),types),old(self).alerts(*final(self)),old(self).pending()<=final(self).pending(),final(self).start(types),final(q).size()==0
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
                proof_decl! { assert(self.index@.drop_last() =~= h.index@);
                assert(old(self).index@.is_prefix_of(self.index@)); }
            }
            proof_decl! {
                assert(self.facts() =~= h.facts().insert(a));
                assert(h.informs(*self));
                advance(types,start,h.facts(),a,tail@,q@);
            }
        }
        proof_decl! {
            crate::fact::finish(types,old(self).facts(),old(q)@,self.facts());
            crate::index::owned(self.index,types,old(self).index@.len() as int);
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).can_take(),ensures old(self).scheduled(*final(self),out),
        old(self).steady(*final(self)),final(self).can_take(),
        match out {
            Some(r)=>old(self).pending().contains(r) && final(self).jobs()<old(self).jobs() && final(self).pending()==old(self).pending().remove(r),
            None=>final(self).pending()==ISet::empty() && old(self).pending()==ISet::empty()
        }))]
    pub(super) fn take(&mut self) -> Option<Reader> {
        self.ready.take()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(d.types),d.ready(),hash_map_inv(&d.frames.callbacks),
        ensures out matches Ok(None) ==> old(self).history()==final(self).history() && (exists |i:u32,j:usize| #[trigger] old(self).stale(d,i,j)),
            out matches Ok(Some(v)) ==> old(self).handoff::<I>(*final(self),d,v@) && d.planned(v@) && d.resolved(),
            out matches Ok(Some(v)) ==> crate::requests::linear(d.bodies(v@))
    ))]
    pub(super) fn plan<I: Interner>(
        &mut self,
        d: &Dispatch<'_>,
        native: I,
    ) -> Result<Option<Vec<FramePlan>>, I::Error> {
        let t = d.types;
        let mut checks = self.index.check(t, Query::Layout);
        let mut render = crate::engine::construction::Pool::new(native);
        let mut lifetimes: Option<super::index::Lifetimes> = None;
        let mut plans = Vec::with_capacity(d.frames.items.len());
        let mut first = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            checks.current(self.index,t),render.sealed(t,checks.book()),lifetimes matches Some(l) ==> l.valid(self.index,t),old(self).handoff::<I>(*self,d,plans@),plans@.len()==i,first==d.frames.offset(d.code@,i as int)
        ))]
        for i in 0..d.frames.items.len() {
            let owner = InstanceId(i as u32);
            let summary = &d.code[d.frames.items[i].index()];
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                checks.current(self.index,t),lifetimes matches Some(l) ==> l.valid(self.index,t),old(self).handoff::<I>(*self,d,plans@),
                forall |k:usize| k<j ==> old(self).linked(d,owner.0,k)
            ))]
            for j in 0..summary.callbacks.len() {
                let Some(&target) = d.frames.callbacks.get(&(owner.0, j)) else {
                    proof_decl! {assert(old(self).stale(d,owner.0,j));}
                    return Ok(None);
                };
                let Some(&template) = d.frames.items.get(target.index()) else {
                    proof_decl! {assert(old(self).stale(d,owner.0,j));}
                    return Ok(None);
                };
                let function = owner.local(summary.callbacks[j].arguments[0]);
                if self.index.elements(function, t).template(t) != Some(template) {
                    proof_decl! {assert(old(self).stale(d,owner.0,j));}
                    return Ok(None);
                }
            }
            let requests = &summary.requests;
            let contract = summary.contract;
            let params: &[Ty] = match contract {
                Some(c) => t.ty_slice(c.params),
                None => &[],
            };
            let mut registers = Vec::with_capacity(requests.len());
            let mut receiver = None;
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                checks.current(self.index,t),render.sealed(t,checks.book()),lifetimes matches Some(l) ==> l.valid(self.index,t),old(self).handoff::<I>(*self,d,plans@),
                receiver == old(self).receiver(owner,j as int),
                old(self).planned::<I>(owner,params@,requests@.take(j as int),t,registers@),registers@.len()==j
            ))]
            for j in 0..requests.len() {
                let at = owner.local(j as u32);
                let req = requests[j];
                let need = if j < params.len() {
                    Need::Wit(params[j])
                } else if req == Ty::OPEN {
                    Need::Store
                } else {
                    Need::Guest(req)
                };
                let (observed, plan, _) =
                    self.index.select(at, t, need, &mut checks, &mut render)?;
                if j == 0 {
                    if let Evidence::One(Value {
                        origin: Provenance::Object(id),
                        ..
                    }) = observed
                    {
                        receiver = Some(id);
                    }
                }
                registers.push(plan);
            }
            let slot = owner.resolve(Place::Result);
            let need = match contract {
                Some(c) => Need::Wit(c.result),
                None => Need::Store,
            };

            let (value, plan, kept) = self.index.select(slot, t, need, &mut checks, &mut render)?;
            let result = plan.site;
            let boundary = match contract {
                None => None,
                Some(c) => {
                    let same = match (t.kind(c.result), value) {
                        (TyKind::Fixed(Aggregate::Array(element)), Evidence::One(v))
                            if v.ty == c.result =>
                        {
                            let elements = self.index.elements(owner.elements(), t);
                            matches!(v.origin, Provenance::Object(_))
                                && matches!(elements,Evidence::One(e) if e.ty==element)
                        }
                        (TyKind::Fixed(Aggregate::Array(_)), _) => false,
                        (_, Evidence::One(v)) => v.ty == c.result,
                        _ => false,
                    };
                    Some((
                        render.signature(t, checks.recipes(), params, c.result, registers.len())?,
                        if kept && same {
                            Conversion::Identity
                        } else {
                            Conversion::Adapt
                        },
                    ))
                }
            };
            let mut captures = Vec::with_capacity(summary.bindings.len());
            if !summary.bindings.is_empty() && lifetimes.is_none() {
                lifetimes = Some(self.index.lifetimes(t));
            }
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                captures@.len()==j,
                forall |k:int| 0<=k<j ==> summary.bindings@[k].selects(self.index@,t,owner,#[trigger] captures@[k])
            ))]
            for j in 0..summary.bindings.len() {
                let plan =
                    summary.bindings[j].select(owner, &self.index, lifetimes.as_ref().unwrap(), t);
                captures.push(plan);
            }
            plans.push(FramePlan {
                receiver,
                owner,
                first,
                captures,
                registers,
                result: result.command(slot, perry_mir::site::Action::Cast, true),
                boundary,
            });
            proof_decl! {
                assert(plans@[i as int].validates(contract,t));
                assert(old(self).delivered::<I>(i as int,d,plans@[i as int]));
                d.frames.next(d.code@,i as int);
            }
            first += summary.calls.len();
        }
        proof_decl! {
            assert(plans@.len()==d.frames.items@.len());
            assert(hash_map_inv(&d.frames.callbacks));
            assert forall |i:u32,j:usize| i<d.frames.items@.len() && j<d.summary(i as int).callbacks@.len() implies
                #[trigger] d.assigned(i,j) by {
                assert(old(self).delivered::<I>(i as int,d,plans@[i as int]));
                assert(old(self).linked(d,i,j));
            }
            assert(d.resolved());
            assert(d.planned(plans@));
            assert(old(self).handoff::<I>(*self,d,plans@));
        }
        Ok(Some(plans))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(changed=>
        requires old(self).valid(d.types),d.ready(),table.size()==d.frames.items@.len(),
            table.marks(*d.frames,old(pooled)@),exists |n:nat| #[trigger] d.frames.total(d.code@,n),
            super::specialize::Applications::candidate(d.code@,old(pooled)@),
        ensures old(self).steady(*final(self)),super::specialize::Applications::candidate(d.code@,final(pooled)@),
            final(self).pending()==old(self).pending(),changed ==> table.any(), !changed ==> final(self).approved(*d)
    ))]
    pub(super) fn refine(
        &mut self,
        d: &Dispatch<'_>,
        table: &super::specialize::Applications,
        pooled: &mut [bool],
    ) -> bool {
        if !table.shared_calls() {
            return false;
        }
        let mut changed = false;
        let mut start = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant start==d.frames.offset(d.code@,i as int),
            self.valid(d.types),old(self).steady(*self),self.pending()==old(self).pending(),super::specialize::Applications::candidate(d.code@,pooled@),
            !changed ==> forall |k:int,h:int| 0<=k<i && d.frames.valid_site(d.code@,k,h) ==> #[trigger] old(self).agrees(*d,k,h)
        ))]
        for i in 0..d.frames.items.len() {
            let body = &d.code[d.frames.items[i].index()];
            proof_decl! {d.frames.next(d.code@,i as int);}
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                self.valid(d.types),old(self).steady(*self),self.pending()==old(self).pending(),super::specialize::Applications::candidate(d.code@,pooled@),
                !changed ==> forall |k:int,h:int| 0<=k<i && d.frames.valid_site(d.code@,k,h) ==> #[trigger] old(self).agrees(*d,k,h),
                !changed ==> forall |h:int| 0<=h<j ==> #[trigger] old(self).agrees(*d,i as int,h)
            ))]
            for j in 0..body.calls.len() {
                let call = d.invoke(InstanceId(i as u32), start, j, &body.calls[j]);
                if table.shared(call.target) && !self.scalar_call(call, d.types) {
                    pooled[body.calls[j].callee.index()] = false;
                    changed = true;
                }
                proof_decl! {assert(!changed ==> old(self).agrees(*d,i as int,j as int));}
            }
            start += body.calls.len();
        }
        proof_decl! {
            assert forall |i:int,j:int| !changed && d.frames.valid_site(d.code@,i,j) implies #[trigger] self.agrees(*d,i,j)
                by {assert(old(self).agrees(*d,i,j));}
        }
        changed
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),ensures
        final(self).pending()==old(self).pending(),old(self).steady(*final(self)),out==old(self).uniform(call,t,call.body.parameters@.len() as int)
    ))]
    fn scalar_call(&mut self, call: super::agenda::Invocation<'_>, t: &TypeTable) -> bool {
        let n = call.body.parameters.len();
        if n > call.site.arguments.len()
            || call.body.rest.is_some()
            || call.site.receiver.is_some()
            || call.site.spread.is_some()
            || !self
                .index
                .elements(call.target.resolve(Place::Result), t)
                .scalar(t)
        {
            return false;
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant k<=call.length(), old(self).steady(*self),self.pending()==old(self).pending(),self.valid(t),old(self).uniform(call,t,k as int)))]
        for k in 0..n {
            let r = call.site.arguments[k];
            let formal = call.body.parameters[k];
            let v = self.index.elements(call.caller.local(r), t);
            if !v.scalar(t) || v != self.index.elements(call.target.local(formal), t) {
                return false;
            }
        }
        true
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

impl Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(_t),ensures
        final(self).valid(_t),old(self).subscribed(*final(self),slot,r)))]
    pub(super) fn subscribe(&mut self, slot: Slot, r: Reader, _t: &TypeTable) {
        let readers = self.readers.entry(slot.0).or_insert(Vec::new());
        if !readers.contains(&r) {
            readers.push(r);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).start(d.types),d.ready(),from<=d.frames.items@.len(),
        ensures old(self).steady(*final(self)),final(self).can_take(), old(self).pending()<=final(self).pending(),
        match out {
            Some(n)=> n+count(d,d.frames.items@.len() as int)==left+count(d,from as int) && final(self).registered(d,from as int,d.frames.items@.len() as int,0),
            None=> count(d,d.frames.items@.len() as int)>left+count(d,from as int),
        }))]
    pub(super) fn register(&mut self, d: &Dispatch<'_>, from: usize, left: usize) -> Option<usize> {
        let mut available = left;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.valid(d.types),old(self).steady(*self),old(self).pending()<=self.pending(),
            self.registered(d,from as int,i as int,0),available+count(d,i as int)==left+count(d,from as int)
        ))]
        for i in from..d.frames.items.len() {
            let owner = InstanceId(i as u32);
            let sites = &d.code[d.frames.items[i].index()].callbacks;
            proof_decl! {step(d,i as int);}
            if sites.len() > available {
                proof_decl! {more(d,i+1,d.frames.items@.len() as int);}
                return None;
            }
            available -= sites.len();
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                self.valid(d.types),old(self).steady(*self),old(self).pending()<=self.pending(),self.registered(d,from as int,i as int,j as nat)
            ))]
            for j in 0..sites.len() {
                let slot = owner.local(sites[j].arguments[0]);
                let reader = Reader(owner, j);
                proof_decl! {let ghost was=*self;}
                self.subscribe(slot, reader, d.types);
                proof_decl! {let ghost mid=*self;}
                self.ready.insert(reader);
                proof_decl! {
                    assert forall |a:Slot,r:Reader| #[trigger] self.listens(a,r) <==> (a==slot && r==reader) || was.listens(a,r)
                        by {assert(self.listens(a,r)==mid.listens(a,r));}
                    assert forall |k:u32,h:usize| from<=k<=i && h<(if k==i {j+1}else{d.summary(k as int).callbacks@.len() as int}) implies #[trigger] self.armed(d,k,h)
                        by { if k!=i || h!=j {assert(was.armed(d,k,h));} }
                }
            }
        }
        Some(available)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),ensures
        old(self).steady(*final(self)), old(self).looked(*final(self),slot,out),
        out==old(self).at(slot),final(self).jobs()==old(self).jobs(),final(self).pending()==old(self).pending(),final(self).can_take()))]
    pub(super) fn lookup(&mut self, slot: Slot, t: &TypeTable) -> Evidence {
        self.index.elements(slot, t)
    }
}
