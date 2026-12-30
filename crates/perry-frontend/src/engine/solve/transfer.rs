use super::{
    HashMap, Idx, Slot,
    agenda::{Agenda, Dispatch},
    contexts::Contexts,
    index::{Bucket, Evidence, Index, Node, Query},
    instances::Candidates,
    property::{Provenance, Value},
    root::{Conversion, FramePlan},
};
use crate::engine::types::Aggregate;

use super::InstanceId;
#[cfg(any(test, verus_keep_ghost))]
use super::fact::{Datum, Fact};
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

#[derive(Clone, Copy)]
pub(super) struct Emission<'a> {
    pub(super) frames: &'a Bodies,
    pub(super) code: &'a [super::body::Summary],
    pub(super) types: &'a TypeTable,
}

pub(super) struct Bodies {
    pub(super) origins: Vec<crate::engine::relation::OriginId>,
    pub(super) groups: HashMap<u32, Vec<InstanceId>>,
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
        ensures old(self).saturated(*final(self),*old(q),*final(q),types),old(self).informs(*final(self)),final(self).start(types),final(q).size()==0,
            crate::fact::solution(types,old(self).facts().union(old(q)@),final(self).facts())
    ))]
    pub(super) fn finish(&mut self, q: &mut Agenda, types: &TypeTable) {
        let mut i = self.index.seed(&q.pending, types);
        q.pending.clear();
        proof_decl! {
            let ghost system=rules(types);
            old(q).scope();
            let ghost start=old(self).index.cut(old(q).pending@);
            crate::index::legal(types);
            system.start(start,self.index.log());
            assert(self.history().take(i as int) =~= old(self).history());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.index.through(types,i as int),self.ready.sound(),i<=self.history().len(),
                system.progress(start,self.index.log(),i as int),old(self).notified(*self,self.history().take(i as int)),
            decreases usize::MAX-i
        ))]
        while i < self.index.len() {
            proof_decl! { let ghost h=*self; }
            let (a, _visited) = self.index.record(i, types);
            #[cfg(test)]
            if matches!(a, Fact::Site(_)) {
                self.probes += _visited;
            }
            if let Some((node, _)) = a.relation() {
                if let Some(readers) = self.readers.get(&node.bucket()) {
                    notify(&mut self.ready, readers);
                }
            }
            proof_decl! {
                let ghost p=h.history().take(i as int);
                let ghost z=self.history().take(i+1);
                assert(z =~= p.push(a));
                assert(old(self).history().is_prefix_of(z));
                assert(!old(self).facts().contains(a)) by {
                    if old(self).facts().contains(a) {
                        let j=old(self).history().index_of(a);assert(self.history()[j]==a);
                    }
                }
                assert forall |r:Reader| #[trigger] self.ready@.contains(r) && !old(self).ready@.contains(r)
                    implies exists |f:Fact| #[trigger] old(self).causes(*self,r,f) by {
                    if h.ready@.contains(r) {
                        let f=choose |f:Fact| #[trigger] old(self).causes(h,r,f);
                        assert(old(self).causes(*self,r,f));
                    } else {assert(old(self).causes(*self,r,a));}
                }
                system.advance(start,h.index.log(),self.index.log(),i as int,_visited);
            }
            i += 1;
        }
        #[cfg(test)]
        {
            self.offers = self.index.offers;
        }
        proof_decl! {
            self.index.drained(types);
            self.index.finite(types);
            system.finish(start,self.index.log());
            assert forall |z:Facts| #[trigger] closed(types,z) implies (start.all()<=z <==> self.facts()<=z) by {
                assert(system.closed(z));
            }
            assert forall |a:Fact,b:Fact,c:Fact| self.facts().contains(a) && self.facts().contains(b)
                && #[trigger] crate::fact::interaction(types,a,b,c) implies self.facts().contains(c)
                by {assert((system.yields)(a,b,c));}
            crate::fact::finish(types,old(self).facts(),old(q)@,self.facts());
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).ready.sound(),
        ensures old(self).scheduled(*final(self),out),old(self).steady(*final(self))))]
    pub(super) fn take(&mut self) -> Option<Reader> {
        self.ready.take()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires d.ready(),d.resolved(),
    old(work).valid(),derived::<I>(old(index)@,d,old(work).nodes@),i<old(work).nodes@.len(),
    old(index).valid(d.types),old(checks).current(*old(index),d.types),old(render).sealed(d.types,old(checks).book()),
    *old(lifetimes) matches Some(l) ==> l.valid(*old(index),d.types),
    ensures out matches Ok(p) ==> {
        let w=final(work).nodes@;
        &&& final(work).valid() && old(work).nodes@.is_prefix_of(w) && derived::<I>(old(index)@,d,w)
        &&& Observations(old(index)@).arranges::<I>(d,w,i as int,p)
        &&& old(index).same(*final(index)) && final(checks).current(*final(index),d.types)
        &&& final(render).sealed(d.types,final(checks).book())
        &&& *final(lifetimes) matches Some(l) ==> l.valid(*final(index),d.types)
    }
))]
fn frame<I: Interner>(
    index: &mut Index,
    d: &Dispatch<'_>,
    work: &mut Contexts,
    i: usize,
    checks: &mut super::index::Checks,
    lifetimes: &mut Option<super::index::Lifetimes>,
    render: &mut crate::engine::construction::Pool<I>,
) -> Result<FramePlan, I::Error> {
    let id = InstanceId(i as u32);
    let node = &work.nodes[i];
    let owner = node.actor;
    proof_decl! {let ghost obs=Observations(old(index)@);let ghost x=*node;}
    let t = d.types;
    let summary = &d.code[d.frames.items[owner.index()].index()];
    let original = owner.resolve(Place::Result);
    let requests = &summary.requests;
    let contract = summary.contract;
    let params: &[Ty] = match contract {
        Some(c) => t.ty_slice(c.params),
        None => &[],
    };
    let mut registers = Vec::with_capacity(requests.len());
    let mut receiver = None;
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            checks.current(*index,t),render.sealed(t,checks.book()),*lifetimes matches Some(l) ==> l.valid(*index,t),old(index).same(*index),
            forall |k:int| 0<=k<j && k<summary.arity ==> (#[trigger] node.key(old(index)@,d).1[k] matches Some(h) ==> registers@[k].site.storage==h),
            receiver == obs.receiver(d,*node,j as int),
            obs.planned::<I>(d,*node,params@,requests@.take(j as int),t,registers@),registers@.len()==j
        ))]
    for j in 0..requests.len() {
        let local = owner.local(j as u32);
        let prior = if j < summary.arity as usize {
            index.demand(d, node, j as u32)
        } else {
            None
        };
        let at = match prior {
            Some(x) => x.source,
            None => index.projected(d, node, local),
        };
        let req = requests[j];
        let need = if j < params.len() {
            Need::Wit(params[j])
        } else if req == Ty::OPEN {
            Need::Store
        } else {
            Need::Guest(req)
        };
        let (observed, plan) = index.select(at, t, need, prior, checks, render)?;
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
            assert(at==node.at(old(index)@,d,j as u32));
            assert(need==request(params@,j as int,req));
        }
        registers.push(plan);
    }
    let demand = if summary.asynchronous {
        None
    } else {
        index.demand(d, node, summary.arity)
    };
    let slot = match demand {
        Some(x) => x.source,
        None => index.projected(d, node, original),
    };
    let need = match contract {
        Some(c) => Need::Wit(c.result),
        None => Need::Store,
    };

    let (value, plan) = index.select(slot, t, need, demand, checks, render)?;
    proof_decl! {let ghost offered=plan;}
    let kept = plan.kept;
    let result = plan.site;
    let boundary = match contract {
        None => None,
        Some(c) => {
            let same = match (t.kind(c.result), value) {
                (TyKind::Fixed(Aggregate::Array(element)), Evidence::One(v))
                    if v.ty == c.result =>
                {
                    let elements = index.elements(owner.elements(), t);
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
        *lifetimes = Some(index.lifetimes(t));
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            captures@.len()==j,
            forall |k:int| 0<=k<j ==> summary.bindings@[k].selects(index@,t,owner,#[trigger] captures@[k])
        ))]
    for j in 0..summary.bindings.len() {
        let plan = index.capture(&summary.bindings[j], owner, lifetimes.as_ref().unwrap(), t);
        captures.push(plan);
    }
    let registers = std::rc::Rc::new(registers);
    let mut calls = Vec::with_capacity(summary.calls.len());
    proof_decl! {
        assert forall |a:RegisterPlan| #[trigger] registers@.contains(a) implies a.authorized::<I>(old(index)@,t) by {
            let k=registers@.index_of(a);
            assert(chooses::<I>(old(index)@,a.source,t,request(params@,k,requests@[k]),a,a.kept));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant
        work.valid(),derived::<I>(old(index)@,d,work.nodes@),
        old(work).nodes@.is_prefix_of(work.nodes@),calls@.len()==j,
        checks.current(*index,t),*lifetimes matches Some(l) ==> l.valid(*index,t),
        old(index).same(*index),obs.routes(d,work.nodes@,owner,registers@,calls@)
    ))]
    for j in 0..summary.calls.len() {
        let out = work
            .require::<I>(d, index, &registers, i, j)
            .ok_or_else(I::invalid)?;
        calls.push(out.index());
    }
    let plan = FramePlan {
        template: d.frames.items[owner.index()],
        calls,
        receiver,
        owner: id,
        captures,
        registers,
        result: result.command(id.resolve(Place::Result), true),
        boundary,
    };
    proof_decl! {
        assert(d.fits(x.key(old(index)@,d),plan.layout()));
        assert(obs.planned::<I>(d,x,inputs(contract,t),requests@,t,plan.registers@));
        assert(obs.receiver(d,x,plan.registers@.len() as int)==receiver);
        assert(chooses::<I>(old(index)@,slot,t,requirement(contract),offered,kept));
        assert(obs.result_at::<I>(d,x,plan,offered));
        assert(obs.delivered::<I>(d,x,plan));
        assert(obs.arranges::<I>(d,work.nodes@,i as int,plan));
    }
    Ok(plan)
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(d.types),d.ready(),d.resolved(),old(self).certified(d),
        roots<=d.frames.items@.len(),d.frames.wired(d.code@),d.frames.graph(d.code@).reachable(roots,d.frames.active@),
        ensures out is Ok ==> old(self).history()==final(self).history() && old(self).ready==final(self).ready && old(self).readers==final(self).readers,
        out matches Ok(v) ==> {
            &&& v.origins==origins && d.resolved() && v.compact()
            &&& (Emission{frames:&v,code:d.code,types:d.types}).ready()
            &&& final(self).valid(d.types) && old(self).handoff::<I>(d,v,roots)
        }
    ))]
    pub(super) fn plan<I: Interner>(
        &mut self,
        d: &Dispatch<'_>,
        native: I,
        roots: usize,
        origins: Vec<crate::engine::relation::OriginId>,
    ) -> Result<Bodies, I::Error> {
        let t = d.types;
        let mut checks = self.index.check(t, Query::Layout);
        let mut render = crate::engine::construction::Pool::new(native);
        let mut lifetimes: Option<super::index::Lifetimes> = None;
        let n = d.frames.items.len();
        let mut plans = Vec::with_capacity(n);

        let mut work = Contexts::new(roots);
        let mut i = 0;
        proof_decl! {
            assert forall |u:int| 0<=u<work.nodes@.len() implies (#[trigger] work.nodes@[u]).basis(d) by {
                let ghost live=|i:u32|d.frames.active@[i as int];
                assert(d.frames.graph(d.code@).covers(roots,live));
                assert(live(u as u32));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.valid(t),self.index@==old(self).index@,self.readers==old(self).readers,self.ready==old(self).ready,
            checks.current(self.index,t),render.sealed(t,checks.book()),lifetimes matches Some(l) ==> l.valid(self.index,t),
            work.valid(),derived::<I>(old(self).index@,d,work.nodes@),crate::contexts::starts(work.nodes@,roots),plans@.len()==i,old(self).staged::<I>(d,work.nodes@,plans@),
            decreases u32::MAX-i))]
        while i < work.nodes.len() {
            proof_decl! {let ghost before=work.nodes@;}
            let plan = frame::<I>(
                &mut self.index,
                d,
                &mut work,
                i,
                &mut checks,
                &mut lifetimes,
                &mut render,
            )?;
            plans.push(plan);
            proof_decl! {
                assert forall |u:int| 0<=u<roots implies (#[trigger] work.nodes@[u]).actor==InstanceId(u as u32) && work.nodes@[u].initial()
                    by {assert(before[u]==work.nodes@[u]);}
            }
            i += 1;
        }
        proof_decl! {
            let ghost w=work;
            let ghost ps=plans@;
        }
        let candidates = Candidates { items: plans };
        let out = candidates.pack(origins, work.groups);
        proof_decl! {old(self).realize::<I>(d,w,ps,out,roots);}
        Ok(out)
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

#[cfg_attr(verus_keep_ghost,verus_spec(ensures final(ready)@==old(ready)@.union(readers@.to_iset()),old(ready).sound()==>final(ready).sound()))]
fn notify(ready: &mut Worklist<Reader>, readers: &[Reader]) {
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant ready@==old(ready)@.union(readers@.take(i as int).to_iset()),old(ready).sound()==>ready.sound()))]
    for i in 0..readers.len() {
        ready.insert(readers[i]);
    }
}

impl Transfer {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(_t),ensures
        final(self).valid(_t),old(self).index==final(self).index,old(self).ready==final(self).ready,
        forall |t:&TypeTable| #[trigger] old(self).valid(t) ==> final(self).valid(t),
        final(self).watchers()==old(self).watchers().insert((slot,r))))]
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
        old(self).steady(*final(self)), old(self).readers==final(self).readers,old(self).ready==final(self).ready,
        out==old(self).at(slot)))]
    pub(super) fn lookup(&mut self, slot: Slot, t: &TypeTable) -> Evidence {
        self.index.elements(slot, t)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Candidates {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.graph(),self.items@.len()<=u32::MAX,
        forall |i:int| live(self.items@,i) ==> (#[trigger] self.items@[i]).owner.0==i,
        ensures out.origins==origins, out.groups==groups,out.represents(self.items@),out.compact()))]
    fn pack(
        self,
        origins: Vec<crate::engine::relation::OriginId>,
        groups: HashMap<u32, Vec<InstanceId>>,
    ) -> Bodies {
        let mut positions = self.partition();
        proof_decl! { let ghost leaders=positions@; }
        let plans = self.items;
        let mut unique = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(it=>invariant
            it.iter.obeys_prophetic_iter_laws(),it.seq()==plans@,i==it.index@,
            picks(plans@,leaders,positions@,unique@,i as int),
            forall |j:int| i<=j<plans@.len() ==> #[trigger] positions@[j]==leaders[j]
        ))]
        for candidate in plans {
            let leader = positions[i];
            positions[i] = if leader == i {
                let rank = unique.len();
                unique.push(candidate);
                rank
            } else {
                positions[leader]
            };
            i += 1;
        }
        let out = Bodies {
            origins,
            groups,
            plans: unique,
            positions,
        };
        proof_decl! { self.project(leaders,out); }
        out
    }
}
