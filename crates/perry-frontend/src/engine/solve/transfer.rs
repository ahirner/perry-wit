use super::{
    HashMap, Idx, Slot,
    agenda::{Agenda, Dispatch},
    fact::{Datum, Fact},
    index::{Bucket, Evidence, Index, Node, Query},
    instances::Layout,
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(d.types),d.ready(),old(self).certified(d),
        ensures out is Ok ==> old(self).history()==final(self).history() && old(self).ready==final(self).ready && old(self).readers==final(self).readers,
        out matches Ok(None) ==> !d.resolved(),
            out matches Ok(Some(v)) ==> old(self).handoff::<I>(*final(self),d,v) && d.planned(v) && d.resolved(),
            out matches Ok(Some(v)) ==> d.compact(v),
            out matches Ok(Some(v)) ==> old(self).congruent(d,v)
    ))]
    pub(super) fn plan<I: Interner>(
        &mut self,
        d: &Dispatch<'_>,
        native: I,
    ) -> Result<Option<Bodies>, I::Error> {
        let t = d.types;
        let mut checks = self.index.check(t, Query::Layout);
        let mut render = crate::engine::construction::Pool::new(native);
        let mut lifetimes: Option<super::index::Lifetimes> = None;
        let n = d.frames.items.len();
        let active = &d.frames.active;
        let mut plans = Vec::with_capacity(n);
        let mut shapes = Vec::with_capacity(n);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            checks.current(self.index,t),render.sealed(t,checks.book()),lifetimes matches Some(l) ==> l.valid(self.index,t),old(self).index@==self.index@,self.valid(t),self.readers==old(self).readers,self.ready==old(self).ready,old(self).selects::<I>(d,shapes@,plans@),plans@.len()==i
        ))]
        for i in 0..d.frames.items.len() {
            if !active[i] {
                shapes.push(None);
                plans.push(None);
                continue;
            }
            let mut codes = Vec::new();
            let owner = InstanceId(i as u32);
            let summary = &d.code[d.frames.items[i].index()];
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant codes@.len()==j,d.edges(i as int,codes@),
                forall |k:usize| k<j ==> old(self).linked(d,owner.0,k)))]
            for j in 0..summary.calls.len() {
                let Some(&target) = d.frames.targets.get(&(owner.0, j)) else {
                    proof_decl! {assert(!d.assigned(owner.0,j));}
                    return Ok(None);
                };
                codes.push(target.index());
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
                checks.current(self.index,t),render.sealed(t,checks.book()),lifetimes matches Some(l) ==> l.valid(self.index,t),old(self).index@==self.index@,self.valid(t),self.readers==old(self).readers,self.ready==old(self).ready,
                receiver == old(self).receiver(d,owner,j as int),
                old(self).planned::<I>(d,owner,params@,requests@.take(j as int),t,registers@),registers@.len()==j
            ))]
            for j in 0..requests.len() {
                let local = owner.local(j as u32);
                let at = match d.frames.homes.get(&local.0) {
                    Some(x) => *x,
                    None => local,
                };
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
                proof_decl! {
                    assert(at==d.home(owner.at(j as u32)));
                    assert(need==request(params@,j as int,req));
                    assert(exists |k:bool| #[trigger] chooses::<I>(old(self).index@,at,t,need,plan,k));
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
            let plan = FramePlan {
                receiver,
                owner,
                captures,
                registers,
                result: result.command(slot, perry_mir::site::Action::Cast, true),
                boundary,
            };
            proof_decl! {
                assert(plan.validates(contract,t));
                assert(old(self).delivered::<I>(i as int,d,plan));
            }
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
            let shape = Layout {
                ports,
                calls: codes,
            };
            proof_decl! {assert(d.layout(i as int,shape,plan));}
            shapes.push(Some(shape));
            plans.push(Some(plan));
        }
        proof_decl! {
            let ghost a=shapes@; let ghost ps=plans@;
            assert forall |i:u32,j:usize| d.frames.valid_site(d.code@,i as int,j as int) implies
                #[trigger] d.assigned(i,j) by {
                assert(old(self).delivered::<I>(i as int,d,ps[i as int].unwrap()));
                assert(old(self).linked(d,i,j));
            }
            assert(d.resolved());
            old(self).graph::<I>(d,a,ps);
        }
        let out = d.pack(&shapes, plans);
        proof_decl! {
            let ghost c=choose |c:Seq<usize>| d.frames.quotient(a,c) && #[trigger] d.picks(a,ps,c,out.positions@,out.plans@);
            old(self).project::<I>(d,a,ps,c,out);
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
