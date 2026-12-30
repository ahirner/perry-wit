use super::{Idx, InstanceId, TemplateId, body::Summary, dependencies::Dependencies};
#[derive(Default)]
pub(super) struct Frames {
    pub(super) items: Vec<TemplateId>,
    pub(super) active: Vec<bool>,
    pub(super) homes: super::HashMap<(u32, u32), super::Slot>,
    pub(super) edges: Calls,
}

pub(super) struct Edge {
    pub(super) target: InstanceId,
    pub(super) inputs: Vec<crate::engine::relation::OriginId>,
    pub(super) fields: Vec<(crate::engine::relation::OriginId, super::Slot)>,
}

#[derive(Default)]
pub(super) struct Calls(Vec<Vec<Option<Edge>>>);

impl Calls {
    #[cfg_attr(verus_keep_ghost,verus_spec(requires site<width,
        ensures final(self)@==match edge{Some(x)=>old(self)@.insert((owner.0,site),x),None=>old(self)@.remove((owner.0,site))}))]
    pub(super) fn link(
        &mut self,
        owner: InstanceId,
        site: usize,
        width: usize,
        edge: Option<Edge>,
    ) {
        let i = owner.index();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self@==old(self)@,decreases i+1-self.0@.len()))]
        while self.0.len() <= i {
            self.0.push(Vec::new());
            proof_decl! {assert(self@ =~= old(self)@);}
        }
        let row = &mut self.0[i];
        if row.is_empty() {
            row.reserve(width);
        }
        proof_decl! {let ghost before=row@;}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant before.is_prefix_of(row@),
           forall |j:int| before.len()<=j<row@.len() ==> (#[trigger] row@[j]) is None,
           decreases site+1-row@.len()))]
        while row.len() <= site {
            row.push(None);
        }
        row[site] = edge;
        proof_decl! {assert(self@ =~= match edge{Some(x)=>old(self)@.insert((owner.0,site),x),None=>old(self)@.remove((owner.0,site))});}
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self@.get((owner.0,site))==match out {Some(e)=>Some(*e),None=>None}))]
    pub(super) fn at(&self, owner: InstanceId, site: usize) -> Option<&Edge> {
        self.0.get(owner.index())?.get(site)?.as_ref()
    }
    #[cfg(test)]
    pub(super) fn count(&self) -> usize {
        self.0.iter().flatten().filter(|e| e.is_some()).count()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Frames {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.wired(code@),roots<=self.items@.len(),ensures self.reachable(code@,roots,out@)))]
    pub(super) fn live(&self, code: &[Summary], roots: usize) -> Vec<bool> {
        let n = self.items.len();
        let mut d = Dependencies::new(n);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.state(code@,i,0,0,d)))]
        for i in 0..roots {
            d.constrain(i, false);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.state(code@,roots,i as int,0,d)))]
        for i in 0..n {
            let b = &code[self.items[i].index()];
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.state(code@,roots,i as int,j as int,d)))]
            for j in 0..b.calls.len() {
                if let Some(edge) = self.edges.at(InstanceId(i as u32), j) {
                    d.require(edge.target.index(), i);
                }
            }
        }
        let mut live = d.greatest();
        proof_decl! { let ghost dead=live@; }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant live@.len()==n,
            forall |k:int| 0<=k<n ==> #[trigger] live@[k]==(dead[k]!=(k<i))))]
        for i in 0..n {
            live[i] = !live[i];
        }
        proof_decl! {assert(live@.map_values(|v:bool| !v) =~= dead);}
        live
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).items@.len()<=u32::MAX,ensures
        out.index()==old(self).items@.len(),
        *final(self)==(Self{items:final(self).items,..*old(self)}),final(self).items@==old(self).items@.push(template)
    ))]
    pub(super) fn allocate(&mut self, template: TemplateId) -> InstanceId {
        let id = InstanceId(self.items.len() as u32);
        self.items.push(template);
        id
    }
}

pub(super) struct Candidates {
    pub(super) items: Vec<FramePlan>,
}

use super::root::FramePlan;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FramePlan {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(self.layout()==other.layout())))]
    fn same_layout(&self, other: &Self) -> bool {
        proof_decl! {
            assert(self.layout().1.len()==self.registers@.len());
            assert(other.layout().1.len()==other.registers@.len());
        }
        if self.result.storage != other.result.storage
            || self.registers.len() != other.registers.len()
        {
            return false;
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |k:int| 0<=k<i ==> #[trigger] self.registers@[k].site.storage==other.registers@[k].site.storage))]
        for i in 0..self.registers.len() {
            if self.registers[i].site.storage != other.registers[i].site.storage {
                proof_decl! {assert(self.layout().1[i as int]!=other.layout().1[i as int]);}
                return false;
            }
        }
        proof_decl! {assert(self.layout().1 =~= other.layout().1);}
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FramePlan {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.safe(classes@.len()),other.safe(classes@.len()),
        ensures out==(self.observation(classes@)==other.observation(classes@))))]
    fn same(&self, other: &Self, classes: &[usize]) -> bool {
        proof_decl! {
            assert(self.observation(classes@).len()==self.calls@.len());
            assert(other.observation(classes@).len()==other.calls@.len());
        }
        if self.calls.len() != other.calls.len() {
            return false;
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            forall |k:int| 0<=k<j ==> classes@[#[trigger] self.calls@[k] as int]==classes@[other.calls@[k] as int]
        ))]
        for j in 0..self.calls.len() {
            if classes[self.calls[j]] != classes[other.calls[j]] {
                proof_decl! {assert(self.observation(classes@)[j as int]!=other.observation(classes@)[j as int]);}
                return false;
            }
        }
        proof_decl! {assert(self.observation(classes@) =~= other.observation(classes@));}
        true
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Candidates {
    #[cfg_attr(verus_keep_ghost,verus_spec(next=>requires self.graph(),prev@.len()==self.items@.len(),
        ensures self.refines(prev@,next@,self.items@.len())))]
    fn refine(&self, prev: &[usize]) -> Vec<usize> {
        let mut next = Vec::with_capacity(self.items.len());
        let mut buckets: super::HashMap<(u32, usize), Vec<usize>> = super::HashMap::default();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            vstd::std_specs::hash::hash_map_inv(&buckets),
            self.refines(prev@,next@,i as nat),self.catalog(prev@,next@,buckets@)
        ))]
        for i in 0..self.items.len() {
            let layout = &self.items[i];
            let key = (layout.template.0, prev[i]);
            proof_decl! {let ghost m=buckets@; let ghost d=next@;}
            let group = buckets.entry(key).or_insert(Vec::new());
            proof_decl! {
                let ghost a=self.items@;let ghost c=prev@;let ghost index=i as int;
                let ghost choice=self.key(c,index); let ghost before=group@;
                assert forall |k:usize| group@.contains(k) <==>
                    k<i && d[k as int]==k && self.group(c,k as int)==key by {
                    assert(m.contains_key(key) && m[key]@.contains(k) <==>
                    k<i && d[k as int]==k && self.group(c,k as int)==key);
                }
            }
            let mut r = i;
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                r==i,forall |h:int| 0<=h<j ==> self.key(c,#[trigger] group@[h] as int)!=choice
            ))]
            for j in 0..group.len() {
                let k = group[j];
                proof_decl! {assert(group@.contains(k));assert(live(self.items@,k as int));}
                if layout.same_layout(&self.items[k]) && layout.same(&self.items[k], prev) {
                    r = k;
                    break;
                }
            }
            proof_decl! {
                assert(r==i ==> forall |k:usize| group@.contains(k) ==> self.key(c,k as int)!=choice) by {
                    if r==i {
                        assert forall |k:usize| group@.contains(k) implies self.key(c,k as int)!=choice by {
                            assert(group@[group@.index_of(k)]==k);
                        }
                    }
                }
                assert(r<i ==> d[r as int]==r && self.key(c,r as int)==choice);
                assert forall |h:int| 0<=h<i && live(a,h) implies (#[trigger] d[h]==r)==(self.key(c,h)==choice) by {
                    let k=d[h];
                    assert(self.key(c,k as int)==self.key(c,h));
                    if self.key(c,h)==choice {assert(group@.contains(k));}
                }
            }
            if r == i {
                group.push(i);
            }
            next.push(r);
            proof_decl! {
                assert(self.refines(c,next@,(i+1) as nat));
                assert forall |p:Partition,h:usize| buckets@.contains_key(p) && #[trigger] buckets@[p]@.contains(h) <==>
                    h<next@.len() && next@[h as int]==h && self.group(c,h as int)==p by {
                    if p==key {
                        assert(buckets@.contains_key(p));
                        assert(buckets@[p]@.contains(h) == (before.contains(h) || (r==i && h==i))) by {
                            broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
                        }
                    } else {
                        assert(m.contains_key(p) && m[p]@.contains(h) <==>
                            h<i && d[h as int]==h && self.group(c,h as int)==p);
                    }
                }
            }
        }
        next
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.graph(),
        ensures self.stable(out@)))]
    pub(super) fn partition(&self) -> Vec<usize> {
        let mut classes = vec![0; self.items.len()];
        proof_decl! {assert(classes@ =~= Seq::new(self.items@.len(),|_:int|0usize));leader_bound(classes@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.coarse(classes@),leaders(classes@).len()<=classes@.len(),
            decreases classes@.len()-leaders(classes@).len()
        ))]
        loop {
            let next = self.refine(&classes);
            proof_decl! {self.distinguish(classes@,next@);assert(vstd::laws_eq::obeys_view_eq::<Vec<usize>>());reveal(vstd::laws_eq::obeys_view_eq);
            leader_bound(next@);}
            if next == classes {
                return next;
            }
            proof_decl! {assert(next@!=classes@);assert(leaders(next@).len()>leaders(classes@).len());}
            classes = next;
        }
    }
}
