use super::{InstanceId, TemplateId};
use crate::engine::relation::OriginId;

use crate::engine::relation::{FORMAL, GLOBAL, RETURNED};

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Ingress {
    Dormant,
    Local,
    Via(InstanceId, usize),
}

#[derive(Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Activity(pub(super) Vec<Ingress>);

#[derive(Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Frames {
    pub(super) items: Vec<TemplateId>,
    pub(super) active: Activity,
    pub(super) source: Vec<Vec<OriginId>>,
    pub(super) homes: super::HashMap<(u32, u32), super::Slot>,
    pub(super) edges: Calls,
}

#[derive(Clone)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Edge {
    pub(super) target: InstanceId,
    pub(super) inputs: Vec<crate::engine::relation::OriginId>,
    pub(super) fields: Vec<(crate::engine::relation::OriginId, super::Slot)>,
}

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct CallRange(u32, u32);

#[derive(Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Calls {
    rows: Vec<CallRange>,
    entries: Vec<Option<Edge>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Calls {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(),site<width,
        ensures (out is Some)==old(self).room((owner.0,site),width),
            out matches Some(k) ==> {
            &&& k<FORMAL && final(self).address((owner.0,site))==Some(k as nat)
            &&& final(self).valid() && old(self).stable(*final(self))
            &&& forall |s:Site| #[trigger] final(self).read(s)==old(self).read(s)
        }))]
    pub(super) fn reserve(&mut self, owner: InstanceId, site: usize, width: usize) -> Option<u32> {
        let i = owner.index();
        if i >= self.rows.len() {
            self.rows.resize(i + 1, CallRange(0, 0));
            proof_decl! {self.rows@.lemma_prefix_index_eq(old(self).rows@);}
        }
        let CallRange(base, n) = self.rows[i];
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
        self.entries.resize(start + width, None);
        proof_decl! {self.entries@.lemma_prefix_index_eq(old(self).entries@);}
        self.rows[i] = CallRange(start as u32, width as u32);
        Some((start + site) as u32)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(),old(self).address((_owner.0,_site))==Some(k as nat),
        ensures final(self).valid(),old(self).stable(*final(self)),
            forall |s:Site| #[trigger] final(self).read(s)==if s==(_owner.0,_site){edge}else{old(self).read(s)}))]
    pub(super) fn link(&mut self, _owner: InstanceId, _site: usize, k: u32, edge: Option<Edge>) {
        self.entries[k as usize] = edge;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures self.read((owner.0,site))==match out{Some(e)=>Some(*e),None=>None}))]
    pub(super) fn at(&self, owner: InstanceId, site: usize) -> Option<&Edge> {
        let CallRange(base, n) = *self.rows.get(owner.index())?;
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

impl Frames {
    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(id=>requires old(self).items@.len()<FORMAL,
        ensures id.0==old(self).items@.len(),final(self).items@==old(self).items@.push(template),final(self).edges==old(self).edges))]
    pub(super) fn allocate(&mut self, template: TemplateId) -> InstanceId {
        let id = InstanceId(self.items.len() as u32);
        self.items.push(template);
        id
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Candidates {
    pub(super) items: Vec<FramePlan>,
}

use super::root::FramePlan;

impl FramePlan {
    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(b=>requires self.legal(classes@.len()),other.legal(classes@.len()),
        ensures b==(self.shape(classes@)==other.shape(classes@))))]
    fn same(&self, other: &Self, classes: &[usize]) -> bool {
        proof_decl! {
            let ghost a=self.shape(classes@);let ghost b=other.shape(classes@);
            assert(a.1.len()==self.registers@.len() && b.1.len()==other.registers@.len());
            assert(a.2.len()==self.calls@.len() && b.2.len()==other.calls@.len());
        }
        if self.result.storage != other.result.storage
            || self.registers.len() != other.registers.len()
            || self.calls.len() != other.calls.len()
        {
            return false;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant forall |k:int|0<=k<i ==> #[trigger] a.1[k]==b.1[k]))]
        for i in 0..self.registers.len() {
            if self.registers[i].site.storage != other.registers[i].site.storage {
                proof_decl! {assert(a.1[i as int]!=b.1[i as int]);}
                return false;
            }
        }
        proof_decl! {assert(a.1 =~= b.1);}
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant forall |k:int|0<=k<j ==> #[trigger] a.2[k]==b.2[k]))]
        for j in 0..self.calls.len() {
            if classes[self.calls[j]] != classes[other.calls[j]] {
                proof_decl! {assert(a.2[j as int]!=b.2[j as int]);}
                return false;
            }
        }
        proof_decl! {assert(a.2 =~= b.2);}
        true
    }
}
impl Candidates {
    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(d=>requires self.graph(),prev@.len()==self.items@.len(),
        ensures self.split(prev@,d@,prev@.len())))]
    fn refine(&self, prev: &[usize]) -> Vec<usize> {
        let mut next = Vec::with_capacity(self.items.len());
        let mut buckets: super::HashMap<(u32, usize), crate::engine::postings::Offsets> =
            super::HashMap::default();
        proof_decl! {
            let ghost c=prev@;
            broadcast use Seq::<_>::lemma_index_contains,vstd::seq_lib::lemma_seq_contains_after_push;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            vstd::std_specs::hash::hash_map_inv(&buckets),
            self.split(c,next@,i as nat),self.index(c,next@,buckets@)))]
        for i in 0..self.items.len() {
            let layout = &self.items[i];
            let key = (layout.template.0, prev[i]);
            let group = buckets
                .entry(key)
                .or_insert(crate::engine::postings::Offsets::empty());
            let mut r = i;
            proof_decl! {let ghost target=self.key(c,i as int);}
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant r==i,
                forall |h:int|0<=h<j ==> self.key(c,#[trigger] group@[h] as int)!=target))]
            for j in 0..group.as_slice().len() {
                let k = group.as_slice()[j];
                if layout.same(&self.items[k], prev) {
                    r = k;
                    break;
                }
            }
            if r == i {
                group.push(i);
            }
            next.push(r);
        }
        next
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(c=>requires self.graph(),ensures self.safe(c@),self.cover(c@)))]
    pub(super) fn partition(&self) -> Vec<usize> {
        let mut classes = vec![0; self.items.len()];
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.cover(classes@),decreases remaining(classes@).len()))]
        loop {
            let next = self.refine(&classes);
            if next == classes {
                proof_decl! {assert(next@==classes@);}
                return next;
            }
            proof_decl! {self.progress(classes@,next@);}
            classes = next;
        }
    }
}

impl Frames {
    pub(super) fn original(&self, id: OriginId) -> Option<OriginId> {
        self.resolve(id, true)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>ensures
        out.is_none() ==> (x.object() matches Some(a) && forall |r| !self.ranked(a,r)),
        out matches Some(y) ==> match x.object() {
        Some(a)=>y.object() matches Some(b) && self.aliases(a,b) && y==x.on(b), None=>y==x
    }))]
    pub(super) fn payload(&self, x: super::Value) -> Option<super::Value> {
        Some(match x.object() {
            Some(o) => x.on(self.resolve(o, false)?),
            None => x,
        })
    }

    /// Checkpoints at powers of two detect cycles without a visited set.
    #[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out=>ensures
        forall |r| !allocation && self.ranked(id,r) ==> out.is_some(),
        out matches Some(y) ==> allocation || self.aliases(id,y)))]
    fn resolve(&self, id: OriginId, allocation: bool) -> Option<OriginId> {
        let mut x = id;
        let mut checkpoint = x;
        let mut n = 0u64;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant allocation || self.reaches(id,x),
            forall |r| !allocation && #[trigger] self.ranked(id,r) ==>
                0<=r(x)<=r(checkpoint) && r(x)+n<=r(id),
            decreases u64::MAX-n))]
        while x.0.0 >= FORMAL && (allocation || x.0.0 < RETURNED) {
            n = n.checked_add(1)?;
            if n & (n - 1) == 0 {
                checkpoint = x;
            }
            let (actor, k) = x.0;
            x = if actor < RETURNED {
                let Ingress::Via(caller, site) = *self.active.0.get((actor - FORMAL) as usize)?
                else {
                    return None;
                };
                let edge = self.edges.at(caller, site)?;
                *edge.inputs.get(k as usize)?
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
                *row.get(pos)?
            };
            if x == checkpoint {
                return None;
            }
        }
        Some(x)
    }
}
