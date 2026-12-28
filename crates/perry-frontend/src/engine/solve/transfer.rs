use super::{
    ExportRoot, HashMap, Reader, Slot, Worklist,
    agenda::Agenda,
    export_root,
    fact::{Datum, Fact},
    index::Index,
    property::{Provenance, Value},
};
use crate::engine::relation::OriginId;
use crate::engine::types::{InstanceId, Ty, TypeListId, TypeTable};

#[cfg(test)]
use super::{
    member::Access,
    property::{Part, Property},
};

pub(super) struct Transfer {
    readers: HashMap<(u32, u32), Vec<Reader>>,
    index: Index,
    ready: Worklist,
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
#[derive(Clone, Copy)]
pub(super) struct Element {
    pub(super) object: OriginId,
    pub(super) slot: Slot,
}
#[derive(Clone, Copy)]
pub(super) struct ListResult {
    pub(super) params: TypeListId,
    pub(super) returned: Provenance,
    pub(super) layout: Ty,
    pub(super) element: Ty,
    pub(super) required: Ty,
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
        ensures old(self).saturated(*final(self),*old(q),types),final(q).size()==0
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
            self.insert(q, a, types);
            proof_decl! { advance(types,start,h.facts(),a,tail@,q@); }
        }
        proof_decl! {crate::fact::finish(types,old(self).facts(),old(q)@,self.facts());}
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).valid(t),
        ensures old(self).added(*final(self),*old(q),*final(q),a,t)))]
    fn insert(&mut self, q: &mut Agenda, a: Fact, t: &TypeTable) {
        #[cfg(test)]
        if matches!(a, Fact::Publish(_, Datum::Value(_)) | Fact::Declare(..)) {
            self.offers += 1;
        }
        let Some(_visited) = self.index.record(a, q, t) else {
            return;
        };
        #[cfg(test)]
        if matches!(a, Fact::Site(_)) {
            self.probes += _visited;
        }
        if let Fact::Publish(i, _) | Fact::Declare(i, ..) = a {
            if let Some(readers) = self.readers.get(&i.0) {
                notify(&mut self.ready, readers);
            }
        }
        proof_decl! {
            let ghost h=*old(self);
            assert(self.facts() =~= h.facts().insert(a));
            assert(self.index@.drop_last() =~= h.index@);
            assert(self.informs(*self));
        }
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).indexed(),ensures old(self).handoff(*final(self),owner,cell,result,out)))]
    pub(super) fn list_root(
        &mut self,
        owner: InstanceId,
        cell: Element,
        result: ListResult,
    ) -> ExportRoot {
        let evidence = self.observe(cell.slot, Reader::Body(owner));
        let direct = match (result.returned, evidence) {
            (Provenance::Object(object), Evidence::One(value)) => {
                cell.object == object
                    && value.ty == result.element
                    && result.layout == result.required
            }
            _ => false,
        };
        export_root(owner, result.params, result.required, direct)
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
fn notify(ready: &mut Worklist, readers: &[Reader]) {
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(ready)@<=ready@,old(ready).sound()==>ready.sound(),forall |j:int| 0<=j<i ==> ready@.contains(#[trigger] readers@[j])))]
    for i in 0..readers.len() {
        ready.insert(readers[i]);
    }
}
