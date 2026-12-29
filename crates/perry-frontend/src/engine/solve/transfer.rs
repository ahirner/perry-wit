use super::{
    HashMap, Idx, Slot,
    agenda::{Agenda, Dispatch},
    contexts::{Context, Contexts, Demand},
    fact::{Datum, Fact},
    index::{Bucket, Evidence, Index, Node, Query},
    instances::{Frames, Layout},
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
pub(super) struct Reader(pub(super) InstanceId, pub(super) usize, pub(super) Topic);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Topic {
    Call,
    Binding,
}

impl Reader {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns Self::call(owner,site)))]
    pub(super) fn call(owner: InstanceId, site: usize) -> Self {
        Self(owner, site, Topic::Call)
    }
}

pub(super) struct Bodies {
    pub(super) plans: Vec<FramePlan>,
    pub(super) positions: Vec<usize>,
}
impl Bodies {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.has(id),ensures *out==self.chosen(id)))]
    pub(super) fn body(&self, id: InstanceId) -> &FramePlan {
        &self.plans[self.positions[id.index()]]
    }
}

pub(super) struct Transfer {
    pub(super) readers: HashMap<Bucket, Vec<Reader>>,
    pub(super) index: Index,
    pub(super) ready: Worklist<Reader>,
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
        ensures old(self).saturated(*final(self),*old(q),types),old(self).informs(*final(self)),final(self).start(types),final(q).size()==0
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
                if let Some((node, _)) = a.relation() {
                    if let Some(readers) = self.readers.get(&node.bucket()) {
                        notify(&mut self.ready, readers);
                        proof_decl! {
                            assert forall |r:Reader| #[trigger] self.ready@.contains(r) && !h.ready@.contains(r) implies
                                watched(h.readers@,r) by {assert(h.watchers().contains((node,r)));}
                        }
                    }
                }
                proof_decl! { assert(self.index@.drop_last() =~= h.index@);
                assert(old(self).index@.is_prefix_of(self.index@)); }
            }
            proof_decl! {
                assert(self.facts() =~= h.facts().insert(a));
                assert(h.informs(*self));
                assert forall |r:Reader| #[trigger] self.ready@.contains(r) && !old(self).ready@.contains(r) implies
                    watched(old(self).readers@,r) by {assert(h.ready@.contains(r) || watched(h.readers@,r));}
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires d.ready(),d.resolved(),node.basis(d),old(self).certified(d),
        old(self).valid(d.types),old(checks).current(old(self).index,d.types),old(render).sealed(d.types,old(checks).book()),
        *old(lifetimes) matches Some(l) ==> l.valid(old(self).index,d.types),
        ensures out matches Ok(p) ==> {
            &&& p.owner==id && old(self).observed().delivered::<I>(d,*node,p)
            &&& old(self).history()==final(self).history() && final(self).valid(d.types)
            &&& old(self).readers==final(self).readers && old(self).ready==final(self).ready
            &&& final(checks).current(final(self).index,d.types) && final(render).sealed(d.types,final(checks).book())
            &&& *final(lifetimes) matches Some(l) ==> l.valid(final(self).index,d.types)
        }
    ))]
    fn frame<I: Interner>(
        &mut self,
        d: &Dispatch<'_>,
        node: &Context,
        id: InstanceId,
        checks: &mut super::index::Checks,
        lifetimes: &mut Option<super::index::Lifetimes>,
        render: &mut crate::engine::construction::Pool<I>,
    ) -> Result<FramePlan, I::Error> {
        let owner = node.actor;
        let demand = &node.result;
        let t = d.types;
        let summary = &d.code[d.frames.items[owner.index()].index()];
        let original = owner.resolve(Place::Result);
        let name = self.index.heap(original, t);
        let requests = &summary.requests;
        let contract = summary.contract;
        let params: &[Ty] = match contract {
            Some(c) => t.ty_slice(c.params),
            None => &[],
        };
        let mut registers = Vec::with_capacity(requests.len());
        let mut receiver = None;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                checks.current(self.index,t),render.sealed(t,checks.book()),*lifetimes matches Some(l) ==> l.valid(self.index,t),old(self).index@==self.index@,self.valid(t),self.readers==old(self).readers,self.ready==old(self).ready,
                receiver == old(self).observed().receiver(d,*node,j as int),
                old(self).observed().planned::<I>(d,*node,params@,requests@.take(j as int),t,registers@),registers@.len()==j
            ))]
        for j in 0..requests.len() {
            let local = owner.local(j as u32);
            let at = self.index.projected(d, local, name, demand);
            let req = requests[j];
            let need = if j < params.len() {
                Need::Wit(params[j])
            } else if req == Ty::OPEN {
                Need::Store
            } else {
                Need::Guest(req)
            };
            let (observed, plan, _) = self.index.select(at, t, need, checks, render)?;
            if j == 0 {
                if let Evidence::One(Value {
                    origin: Provenance::Object(id),
                    ..
                }) = observed
                {
                    receiver = Some(id);
                }
            }
            proof_decl! {
                assert(at==node.at(old(self).index@,d,j as u32));
                assert(need==request(params@,j as int,req));
                assert(exists |k:bool| #[trigger] chooses::<I>(old(self).index@,at,t,need,plan,k));
            }
            registers.push(plan);
        }
        let slot = match demand {
            Some(v) => v.slot,
            None => original,
        };
        let need = match contract {
            Some(c) => Need::Wit(c.result),
            None => Need::Store,
        };

        let (value, plan, kept) = self.index.select(slot, t, need, checks, render)?;
        proof_decl! {let ghost offered=plan;}
        let mut result = plan.site;
        if let Some(v) = demand {
            result.storage = v.layout;
        }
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
            *lifetimes = Some(self.index.lifetimes(t));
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
        let plan = FramePlan {
            receiver,
            owner: id,
            captures,
            registers,
            result: result.command(
                id.resolve(Place::Result),
                perry_mir::site::Action::Cast,
                true,
            ),
            boundary,
        };
        proof_decl! {
            assert(plan.validates(contract,t));
            assert(old(self).observed().planned::<I>(d,*node,inputs(contract,t),requests@,t,plan.registers@));
            assert(old(self).observed().receiver(d,*node,plan.registers@.len() as int)==receiver);
            assert(chooses::<I>(old(self).index@,slot,t,requirement(contract),offered,kept));
            assert(old(self).observed().result_at::<I>(d,*node,plan,offered,kept));
            assert(old(self).observed().delivered::<I>(d,*node,plan));
        }
        Ok(plan)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires d.ready(),d.resolved(),old(self).valid(d.types),
        old(work).bound(d),derived(old(self).index@,d,old(work).nodes@),i<old(work).nodes@.len(),old(self).observed().delivered::<I>(d,old(work).nodes@[i as int],*plan),
        ensures out matches Ok(x) ==> {
            let o=old(work).nodes@[i as int].actor;
            &&& old(self).index.same(final(self).index) && final(self).readers==old(self).readers && final(self).ready==old(self).ready
            &&& final(work).bound(d) && old(work).nodes@.is_prefix_of(final(work).nodes@) && derived(old(self).index@,d,final(work).nodes@)
            &&& old(self).observed().routes(d,final(work).nodes@,o,*plan,x.calls@)
            &&& x.ports@==d.ports(o.0 as int,*plan) && x.calls@.len()==d.summary(o.0 as int).calls@.len()
        }
    ))]
    fn shape<I: Interner>(
        &mut self,
        d: &Dispatch<'_>,
        work: &mut Contexts,
        i: usize,
        plan: &FramePlan,
    ) -> Result<Layout, I::Error> {
        let owner = work.nodes[i].actor;
        let t = d.types;
        let summary = &d.code[d.frames.items[owner.index()].index()];
        let name = self.index.heap(owner.resolve(Place::Result), t);
        let mut ports = Vec::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                ports@.len()==j,forall |k:int| 0<=k<j ==> #[trigger] ports@[k]==plan.registers@[summary.parameters@[k] as int].site.storage
            ))]
        for j in 0..summary.parameters.len() {
            ports.push(plan.registers[summary.parameters[j] as usize].site.storage);
        }
        proof_decl! {let ghost initial=ports@;let ghost m=initial.len();
        assert(initial =~= summary.parameters@.map_values(|r:u32|plan.registers@[r as int].site.storage));}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                ports@.len()==m+j,forall |k:int| 0<=k<ports@.len() ==> #[trigger] ports@[k]==if k<m {initial[k]}
                    else {plan.registers@[summary.links@[k-m].local as int].site.storage}
            ))]
        for j in 0..summary.links.len() {
            ports.push(plan.registers[summary.links[j].local as usize].site.storage);
        }
        proof_decl! {assert(ports@ =~= initial+summary.links@.map_values(|l:crate::body::Link|plan.registers@[l.local as int].site.storage));}
        ports.push(plan.result.storage);
        let mut codes = Vec::with_capacity(summary.calls.len());
        proof_decl! {let ghost fixed=ports@;let ghost n=fixed.len();}
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
                work.bound(d),derived(old(self).index@,d,work.nodes@),old(work).nodes@.is_prefix_of(work.nodes@),codes@.len()==j,
                self.valid(t),self.index@==old(self).index@,
                old(self).index.same(self.index),self.readers==old(self).readers,self.ready==old(self).ready,
                old(self).observed().routes(d,work.nodes@,owner,*plan,codes@),
                ports@.len()==n+j,forall |k:int| 0<=k<ports@.len() ==> #[trigger] ports@[k]==if k<n {fixed[k]}
                    else {plan.registers@[summary.calls@[k-n].inputs.result as int].site.storage}
            ))]
        for j in 0..summary.calls.len() {
            let demand = &work.nodes[i].result;
            let (next, call) = d.invoke(owner, j);
            let r = call.site.result;
            let layout = plan.registers[r as usize].site.storage;
            ports.push(layout);
            let local = owner.local(r);
            let result = if !call.body.asynchronous
                && self.index.heap(local, t).is_some()
                && self.index.heap(next.resolve(Place::Result), t).is_some()
            {
                let slot = self.index.projected(d, local, name, demand);
                let mut fields = HashMap::default();
                if let Some(links) = d.frames.links.get(&(owner.0, j)) {
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant
                           hash_map_inv(&fields),self.valid(t),old(self).index.same(self.index),
                           fields@==children(old(self).index@,d,name,*demand,links@.take(k as int))
                        ))]
                    for k in 0..links.len() {
                        let (o, x) = links[k];
                        let at = self.index.projected(d, x, name, demand);
                        fields.insert(o.0, at);
                        proof_decl! {
                            assert(links@.take(k+1).drop_last() =~= links@.take(k as int));
                            assert(links@.take(k+1).last()==(o,x));
                        }
                    }
                }
                Some(Demand {
                    slot,
                    layout,
                    fields,
                })
            } else {
                None
            };
            proof_decl! {
                let ghost before=work.nodes@;
                let ghost x=Context{actor:next,result};
                assert(x.basis(d));
                assert(before[i as int].receives(old(self).index@,d,x,j));
                assert(x.key()==old(self).observed().expected(d,owner,j as int,*plan));
            }
            let out = work
                .require(Context {
                    actor: next,
                    result,
                })
                .ok_or_else(I::invalid)?;
            proof_decl! {
                assert(before.is_prefix_of(work.nodes@));
                assert forall |u:int| 0<=u<work.nodes@.len() && (#[trigger] work.nodes@[u]).result is Some implies
                    exists |k:int,j:usize| 0<=k<u && #[trigger] work.nodes@[k].receives(old(self).index@,d,work.nodes@[u],j) by {
                    if u<before.len(){
                        assert(work.nodes@[u]==before[u]);
                        let (k,l)=choose |k:int,l:usize| 0<=k<u && #[trigger] before[k].receives(old(self).index@,d,before[u],l);
                        assert(work.nodes@[k].receives(old(self).index@,d,work.nodes@[u],l));
                    }else{
                        assert(work.nodes@[i as int].receives(old(self).index@,d,work.nodes@[u],j));
                    }
                }
                assert(old(work).nodes@.is_prefix_of(work.nodes@));
            }
            codes.push(out.index());
        }
        let shape = Layout {
            ports,
            calls: codes,
        };
        proof_decl! {assert(shape.ports@ =~= d.ports(owner.0 as int,*plan));}
        Ok(shape)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(d.types),d.ready(),old(self).certified(d),
        roots<=d.frames.items@.len(),d.frames.wired(d.code@),d.frames.reachable(d.code@,roots,d.frames.active@),
        ensures out is Ok ==> old(self).history()==final(self).history() && old(self).ready==final(self).ready && old(self).readers==final(self).readers,
        out matches Ok(None) ==> !d.resolved() && final(image).origins==old(image).origins,
        out matches Ok(Some(v)) ==> {
            let e=Dispatch{frames:final(image),code:d.code,types:d.types};
            &&& final(image).origins==old(image).origins && d.resolved() && e.ready() && e.resolved()
            &&& e.planned(v) && e.compact(v)
            &&& final(self).valid(d.types) && old(self).handoff::<I>(d,&e,v,roots)
        }
    ))]
    pub(super) fn plan<I: Interner>(
        &mut self,
        d: &Dispatch<'_>,
        native: I,
        roots: usize,
        image: &mut Frames,
    ) -> Result<Option<Bodies>, I::Error> {
        let t = d.types;
        let mut checks = self.index.check(t, Query::Layout);
        let mut render = crate::engine::construction::Pool::new(native);
        let mut lifetimes: Option<super::index::Lifetimes> = None;
        let n = d.frames.items.len();
        if !d.complete() {
            return Ok(None);
        }
        let mut plans = Vec::with_capacity(n);
        let mut shapes = Vec::with_capacity(n);
        let mut work = Contexts::new(roots);
        let mut i = 0;
        proof_decl! {
            assert forall |u:int| 0<=u<work.nodes@.len() implies (#[trigger] work.nodes@[u]).basis(d) by {
                assert(!d.frames.active@.map_values(|v:bool|!v)[u]);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.valid(t),self.index@==old(self).index@,self.readers==old(self).readers,self.ready==old(self).ready,
            checks.current(self.index,t),render.sealed(t,checks.book()),lifetimes matches Some(l) ==> l.valid(self.index,t),
            work.bound(d),derived(old(self).index@,d,work.nodes@),crate::contexts::starts(work.nodes@,roots),shapes@.len()==i,old(self).staged::<I>(d,work.nodes@,shapes@,plans@),
            decreases u32::MAX-i))]
        while i < work.nodes.len() {
            let id = InstanceId(i as u32);
            let plan = self.frame::<I>(
                d,
                &work.nodes[i],
                id,
                &mut checks,
                &mut lifetimes,
                &mut render,
            )?;
            proof_decl! {let ghost before=work.nodes@;}
            let shape = self.shape::<I>(d, &mut work, i, &plan)?;
            proof_decl! {
                assert(work.nodes@[i as int]==before[i as int]);
                assert(old(self).observed().delivered::<I>(d,work.nodes@[i as int],plan));
                assert forall |u:int| 0<=u<roots implies #[trigger] work.nodes@[u]==(Context{actor:InstanceId(u as u32),result:None}) by {
                    assert(before[u]==work.nodes@[u]);
                }
                assert(old(self).staged::<I>(d,work.nodes@,shapes@,plans@));
            }
            shapes.push(Some(shape));
            plans.push(Some(plan));
            i += 1;
        }
        let mut origins = Vec::new();
        std::mem::swap(&mut image.origins, &mut origins);
        proof_decl! {old(self).assembled::<I>(d,work,shapes@,plans@);}
        *image = work.issue(d, &shapes, origins);
        let e = &Dispatch {
            frames: image,
            code: d.code,
            types: t,
        };
        proof_decl! {
            let ghost a=shapes@; let ghost ps=plans@;
            old(self).rebase::<I>(d,e,work,a,ps);
        }
        let out = e.pack(&shapes, plans);
        proof_decl! {
            let ghost c=choose |c:Seq<usize>| e.frames.quotient(a,c) && #[trigger] e.picks(a,ps,c,out.positions@,out.plans@);
            old(self).project(e,a,ps,c,out);
            old(self).agree::<I>(d,e,work,a,ps,out);
            old(self).cover(d,e,work.nodes@,a,out,roots);
            assert forall |i:int| 0<=i<out.plans@.len() implies {
                let p=#[trigger] out.plans@[i];
                old(self).observed().delivered::<I>(d,work.nodes@[p.owner.0 as int],p)
            } by {
                assert(ps[out.plans@[i].owner.0 as int]==Some(out.plans@[i]));
            }
            assert(old(self).handoff::<I>(d,e,out,roots));
        }
        Ok(Some(out))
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

#[cfg_attr(verus_keep_ghost,verus_spec(ensures final(ready)@==old(ready)@.union(readers@.to_iset()),old(ready)@<=final(ready)@,old(ready).sound()==>final(ready).sound(),forall |r:Reader| #[trigger] readers@.contains(r)==>final(ready)@.contains(r)))]
fn notify(ready: &mut Worklist<Reader>, readers: &[Reader]) {
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant ready@==old(ready)@.union(readers@.take(i as int).to_iset()),old(ready)@<=ready@,old(ready).sound()==>ready.sound(),forall |j:int| 0<=j<i ==> ready@.contains(#[trigger] readers@[j])))]
    for i in 0..readers.len() {
        ready.insert(readers[i]);
        proof_decl! {
            let ghost p=readers@.take(i as int);
            assert(readers@.take(i+1) =~= p.push(readers@[i as int]));
            assert(ready@ =~= old(ready)@.union(p.push(readers@[i as int]).to_iset()));
        }
    }
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(_t),ensures
        final(self).valid(_t),old(self).subscribed(*final(self),slot,r)))]
    pub(super) fn subscribe(&mut self, slot: Node, r: Reader, _t: &TypeTable) {
        let readers = self.readers.entry(slot.bucket()).or_insert(Vec::new());
        if !readers.contains(&r) {
            readers.push(r);
        }
        proof_decl! {
            assert(self.watchers() =~= old(self).watchers().insert((slot,r)));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),ensures
        old(self).steady(*final(self)), old(self).looked(*final(self),slot,out),
        out==old(self).at(slot),final(self).jobs()==old(self).jobs(),final(self).pending()==old(self).pending(),final(self).can_take()))]
    pub(super) fn lookup(&mut self, slot: Slot, t: &TypeTable) -> Evidence {
        self.index.elements(slot, t)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Dispatch<'_> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.ready(),ensures out==self.resolved()))]
    fn complete(&self) -> bool {
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |u:u32,v:usize| u<i && self.frames.valid_site(self.code@,u as int,v as int) ==> #[trigger] self.assigned(u,v)
        ))]
        for i in 0..self.frames.items.len() {
            let owner = i as u32;
            if self.frames.active[i] {
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                    forall |v:usize| v<j ==> #[trigger] self.assigned(owner,v)
                ))]
                for j in 0..self.code[self.frames.items[i].index()].calls.len() {
                    let Some(&next) = self.frames.targets.get(&(owner, j)) else {
                        proof_decl! {assert(!self.assigned(owner,j));}
                        return false;
                    };
                    if next.index() >= self.frames.items.len() || !self.frames.active[next.index()]
                    {
                        proof_decl! {assert(!self.assigned(owner,j));}
                        return false;
                    }
                }
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.frames.graph(shapes@),plans@.len()==shapes@.len(),
        forall |i:int| live(shapes@,i) ==> (#[trigger] plans@[i] matches Some(p) && p.owner.0==i),
        ensures out.positions@.len()==shapes@.len(),exists |c:Seq<usize>| self.frames.quotient(shapes@,c)
            && #[trigger] self.picks(shapes@,plans@,c,out.positions@,out.plans@)
    ))]
    fn pack(&self, shapes: &[Option<Layout>], mut plans: Vec<Option<FramePlan>>) -> Bodies {
        let n = shapes.len();
        let active = &self.frames.active;
        proof_decl! { let ghost ps=plans@;let ghost a=shapes@; }
        let leaders = self.frames.partition(shapes);
        let mut positions = Vec::with_capacity(n);
        let mut unique = Vec::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            plans@.len()==n,forall |h:int| i<=h<n ==> #[trigger] plans@[h]==ps[h],
            positions@.len()==i,self.picks(a,ps,leaders@,positions@,unique@)
        ))]
        for i in 0..n {
            if !active[i] {
                positions.push(usize::MAX);
            } else if leaders[i] == i {
                positions.push(unique.len());
                unique.push(plans[i].take().unwrap());
            } else {
                positions.push(positions[leaders[i]]);
            }
        }
        let out = Bodies {
            plans: unique,
            positions,
        };
        proof_decl! {assert(self.picks(a,ps,leaders@,out.positions@,out.plans@));}
        out
    }
}
