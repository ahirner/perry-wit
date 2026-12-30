use super::{Idx, InstanceId, TemplateId};
use crate::engine::relation::OriginId;

use crate::engine::relation::{FORMAL, GLOBAL, RETURNED};

#[derive(Clone, Copy)]
pub(super) enum Ingress {
    Dormant,
    Local,
    Via(InstanceId, usize),
}

#[derive(Default)]
pub(super) struct Activity(pub(super) Vec<Ingress>);

#[derive(Default)]
pub(super) struct Frames {
    pub(super) items: Vec<TemplateId>,
    pub(super) active: Activity,
    pub(super) source: Vec<Vec<OriginId>>,
    pub(super) homes: super::HashMap<(u32, u32), super::Slot>,
    pub(super) edges: Calls,
}

pub(super) struct Edge {
    pub(super) target: InstanceId,
    pub(super) inputs: Vec<crate::engine::relation::OriginId>,
    pub(super) fields: Vec<(crate::engine::relation::OriginId, super::Slot)>,
}

#[derive(Default)]
pub(super) struct Calls {
    rows: Vec<(u32, u32)>,
    entries: Vec<Option<Edge>>,
}

impl Calls {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(),site<width,
        ensures out matches Some(k) ==> {
            &&& final(self).valid() && old(self)@==final(self)@
            &&& final(self).offset((owner.0,site))==Some(k) && k<FORMAL
            &&& old(self).extends(*final(self))
        }))]
    pub(super) fn reserve(&mut self, owner: InstanceId, site: usize, width: usize) -> Option<u32> {
        let i = owner.index();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.valid(),old(self).extends(*self),self@==old(self)@,decreases i+1-self.rows@.len()))]
        while self.rows.len() <= i {
            self.rows.push((0, 0));
            proof_decl! {assert(self@ =~= old(self)@);}
        }
        let (base, n) = self.rows[i];
        if n > 0 {
            return if site < n as usize {
                Some(base + site as u32)
            } else {
                None
            };
        }
        let start = self.entries.len();
        if width > FORMAL as usize - start {
            return None;
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.entries@.len()==start+_j,
            old(self).entries@.is_prefix_of(self.entries@),old(self).entries@.len()==start,
            forall |k:int| start<=k<start+_j ==> (#[trigger] self.entries@[k]) is None,
            self.valid(),self@==old(self)@,old(self).extends(*self)))]
        for _j in 0..width {
            self.entries.push(None);
            proof_decl! {assert(self@ =~= old(self)@);}
        }
        self.rows[i] = (start as u32, width as u32);
        proof_decl! {assert(self@ =~= old(self)@);}
        Some((start + site) as u32)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).valid(),old(self).offset((_owner.0,_site))==Some(k),
        ensures final(self).valid(),old(self).extends(*final(self)),final(self).offset((_owner.0,_site))==Some(k),
            final(self)@==match edge{Some(x)=>old(self)@.insert((_owner.0,_site),x),None=>old(self)@.remove((_owner.0,_site))}))]
    pub(super) fn link(&mut self, _owner: InstanceId, _site: usize, k: u32, edge: Option<Edge>) {
        self.entries[k as usize] = edge;
        proof_decl! {
            assert(self@ =~= match edge{Some(x)=>old(self)@.insert((_owner.0,_site),x),None=>old(self)@.remove((_owner.0,_site))});
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self@.get((owner.0,site))==match out {Some(e)=>Some(*e),None=>None}))]
    pub(super) fn at(&self, owner: InstanceId, site: usize) -> Option<&Edge> {
        let (base, n) = *self.rows.get(owner.index())?;
        if site >= n as usize {
            return None;
        }
        self.entries
            .get(base.checked_add(site as u32)? as usize)?
            .as_ref()
    }
    #[cfg(test)]
    pub(super) fn count(&self) -> usize {
        self.entries.iter().filter(|e| e.is_some()).count()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Frames {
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
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.safe(classes@.len()),other.safe(classes@.len()),
        ensures out==(self.layout()==other.layout() && self.observation(classes@)==other.observation(classes@))))]
    fn same(&self, other: &Self, classes: &[usize]) -> bool {
        proof_decl! {
            assert(self.layout().1.len()==self.registers@.len() && other.layout().1.len()==other.registers@.len());
            assert(self.observation(classes@).len()==self.calls@.len() && other.observation(classes@).len()==other.calls@.len());
        }
        if self.result.storage != other.result.storage
            || self.registers.len() != other.registers.len()
            || self.calls.len() != other.calls.len()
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
        let mut buckets: super::HashMap<(u32, usize), crate::engine::postings::Offsets> =
            super::HashMap::default();
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            vstd::std_specs::hash::hash_map_inv(&buckets),
            self.refines(prev@,next@,i as nat),self.catalog(prev@,next@,buckets@)
        ))]
        for i in 0..self.items.len() {
            let layout = &self.items[i];
            let key = (layout.template.0, prev[i]);
            proof_decl! {let ghost m=buckets@; let ghost d=next@;}
            let group = buckets
                .entry(key)
                .or_insert(crate::engine::postings::Offsets::empty());
            proof_decl! {
                let ghost a=self.items@;let ghost c=prev@;let ghost index=i as int;
                let ghost choice=self.key(c,index); let ghost before=group@;
            }
            let mut r = i;
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                r==i,forall |h:int| 0<=h<j ==> self.key(c,#[trigger] group@[h] as int)!=choice
            ))]
            for j in 0..group.as_slice().len() {
                let k = group.as_slice()[j];
                proof_decl! {assert(group@.contains(k));assert(live(self.items@,k as int));}
                if layout.same(&self.items[k], prev) {
                    r = k;
                    break;
                }
            }
            proof_decl! {
                assert(r<i ==> d[r as int]==r && self.key(c,r as int)==choice);
                assert forall |h:int| 0<=h<i && live(a,h) implies (#[trigger] d[h]==r)==(self.key(c,h)==choice) by {
                    let k=d[h];
                    assert(self.key(c,k as int)==self.key(c,h));
                    if self.key(c,h)==choice {
                        assert(group@.contains(k));
                        assert(group@[group@.index_of(k)]==k);
                    }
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
        proof_decl! {assert(classes@ =~= Seq::new(self.items@.len(),|_:int|0usize));}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.coarse(classes@),decreases followers(classes@).len()
        ))]
        loop {
            let next = self.refine(&classes);
            proof_decl! {self.distinguish(classes@,next@);assert(vstd::laws_eq::obeys_view_eq::<Vec<usize>>());reveal(vstd::laws_eq::obeys_view_eq);}
            if next == classes {
                return next;
            }
            proof_decl! {assert(next@!=classes@);}
            classes = next;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Frames {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires x.forwarded(),ensures out==self.parent(x)))]
    fn follow(&self, x: OriginId) -> Option<OriginId> {
        let (actor, k) = x.0;
        if actor < RETURNED {
            let Ingress::Via(caller, site) = *self.active.0.get((actor - FORMAL) as usize)? else {
                return None;
            };
            let edge = self.edges.at(caller, site)?;
            Some(*edge.inputs.get(k as usize)?)
        } else {
            let site = if actor >= GLOBAL {
                actor - GLOBAL
            } else {
                actor - RETURNED
            };
            let edge = self.edges.entries.get(site as usize)?.as_ref()?;
            let row = self.source.get(edge.target.index())?;
            if edge.inputs.len() >= row.len() {
                return None;
            }
            let pos = (edge.inputs.len() + 1).checked_add(k as usize)?;
            Some(*row.get(pos)?)
        }
    }

    /// Checkpoints at powers of two detect cycles without a visited set.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.owner(id)))]
    pub(super) fn original(&self, id: OriginId) -> Option<OriginId> {
        let mut x = id;
        let mut checkpoint = x;
        let mut n = 0u64;
        proof_decl! {let ghost p=self.parents();let ghost answer=step(p,id,u64::MAX as nat); stable(p,u64::MAX as nat,id);}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            answer.is_some()==step(p,x,u64::MAX as nat).is_some(),
            answer is Some ==> {
                let r=step(p,x,u64::MAX as nat).unwrap();
                &&& answer.unwrap().0==r.0 && answer.unwrap().1==n+r.1<=u64::MAX
                &&& step(p,checkpoint,u64::MAX as nat) is Some && step(p,checkpoint,u64::MAX as nat).unwrap().1>=r.1
            },
            decreases u64::MAX-n))]
        while x.forwarded() {
            proof_decl! {relay(p,x);}
            n = n.checked_add(1)?;
            if n & (n - 1) == 0 {
                checkpoint = x;
            }
            x = self.follow(x)?;
            if x == checkpoint {
                return None;
            }
        }
        Some(x)
    }
}
