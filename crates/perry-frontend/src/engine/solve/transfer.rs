use super::{
    ExportRoot, InventoryId, Reader, Worklist,
    agenda::{Agenda, Dispatch, Input},
    body::Summary,
    export_root,
    fact::{Datum, Fact, Use},
    index::Index,
    property::{Provenance, Value},
};
use crate::engine::relation::Binding;
use crate::engine::types::{IdxVec, InstanceId, OriginId, Ty, TypeListId, TypeTable};

#[cfg(test)]
use super::{
    member::Access,
    property::{Part, Property},
};

pub(super) struct Transfer {
    pub(super) rows: IdxVec<InventoryId, Vec<Reader>>,
    objects: IdxVec<OriginId, ()>,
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
    pub(super) slot: InventoryId,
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
            rows: IdxVec::default(),
            objects: IdxVec::default(),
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
    #[cfg_attr(verus_keep_ghost,verus_spec(id=>requires old(self).can_row(),ensures old(self).allocated(*final(self),id)))]
    pub(super) fn allocate(&mut self) -> InventoryId {
        self.rows.push(Vec::new())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).space_for(n as nat),
        ensures old(self).bound(*final(self),out,n as nat)))]
    pub(super) fn bind(&mut self, n: usize) -> Binding<InventoryId> {
        let mut places = Vec::with_capacity(n);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            old(self).reserved(*self,_i as nat),places@.len()==_i,
            forall |j:int| 0<=j<_i ==> (#[trigger] places@[j]).0==old(self).rows@.len()+j
        ))]
        for _i in 0..n {
            places.push(self.allocate());
        }
        Binding {
            places,
            receiver: self.allocate(),
            result: self.allocate(),
            thrown: self.allocate(),
            escaped: self.allocate(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(id=>requires old(self).can_object(),ensures old(self).created(*final(self),id)))]
    pub(super) fn object(&mut self) -> OriginId {
        self.objects.push(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).start(*old(q),_types),s.defined(),
        ensures out is Some <==> old(self).room_for(s),out is None ==> *old(self)==*final(self) && *old(q)==*final(q),
            out is Some ==> old(self).installed(*final(self),*old(q),*final(q),s,out->Some_0,_types)
    ))]
    pub(super) fn install(
        &mut self,
        q: &mut Agenda,
        s: &Summary,
        _types: &TypeTable,
    ) -> Option<Binding<InventoryId>> {
        let limit = u32::MAX as usize;
        if self.rows.len().saturating_add(s.size).saturating_add(4) > limit
            || self.objects.len().saturating_add(s.allocations.len()) > limit
        {
            return None;
        }
        let b = self.bind(s.size);
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.start(*q,_types),q@==s.literals(old(q)@,&b,j as nat)))]
        for j in 0..s.constants.len() {
            let (i, value) = s.constants[j];
            q.admit(b.places[i], Input::Supplied(value));
        }
        proof_decl! { let ghost seed=q@; }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant self.start(*q,_types),self.facts()==old(self).facts(),
            self.rows@.len()==old(self).rows@.len()+s.size+4, self.objects@.len()==old(self).objects@.len()+j,
            q@==s.created(seed,&b,old(self).objects@.len(),j as nat)))]
        for j in 0..s.allocations.len() {
            let (i, ty) = s.allocations[j];
            let origin = Provenance::Object(self.object());
            q.admit(b.places[i], Input::Supplied(Value { ty, origin }));
        }
        proof_decl! { let ghost prefix=*q; }
        if !q.body_effects(&b, &s.actions, &s.members) {
            return None;
        }
        proof_decl! { assert(prefix.body(*q,&b,s.actions@,s.members@,true)); }
        Some(b)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>
        requires old(self).start(*old(q),types),dispatch.ready(),old(self).live(dispatch.undefined),
        ensures ok,old(self).executed(*final(self),*old(q),*dispatch,types),final(q).size()==0
    ))]
    pub(super) fn execute(
        &mut self,
        q: &mut Agenda,
        dispatch: &Dispatch<'_>,
        types: &TypeTable,
    ) -> bool {
        if !dispatch.submit(q) {
            return false;
        }
        proof_decl! {
            assert forall |f:Fact| #[trigger] q@.contains(f) implies self.fits(f) by {}
            let ghost all=*q;
        }
        self.finish(q, types);
        proof_decl! { assert(dispatch.submitted(*old(q),all)); }
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).start(*old(q),types),
        ensures old(self).saturated(*final(self),*old(q),types),final(q).size()==0
    ))]
    pub(super) fn finish(&mut self, q: &mut Agenda, types: &TypeTable) {
        proof_decl! {
            let ghost start=old(self).facts().union(old(q)@);
            let ghost universe=self.universe();
            assert(closed(types,universe));
            assert(start<=universe);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.valid(types),frontier(types,start,self.facts(),q@),old(self).informs(*self),old(self).cost(*self,old(q).size(),q.size(),types),
            decreases usize::MAX-self.index@.len(),q.size()
        ))]
        while let Some(a) = q.take() {
            proof_decl! {
                let ghost h=*self;
                let ghost tail=*q;
                assert(tail@.insert(a).contains(a));
                assert(h.facts().union(tail@.insert(a))<=universe);
                assert(universe.contains(a));
            }
            self.insert(q, a, types);
            proof_decl! { advance(types,start,h.facts(),a,tail@,q@); }
        }
        proof_decl! {crate::fact::finish(types,old(self).facts(),old(q)@,self.facts());}
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).valid(t),old(self).fits(a),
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
            notify(&mut self.ready, &self.rows[i]);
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).live(slot),old(self).indexed(),ensures old(self).observed(*final(self),slot,r,out)))]
    pub(super) fn observe(&mut self, slot: InventoryId, r: Reader) -> Evidence {
        let readers = &mut self.rows[slot];
        if !readers.contains(&r) {
            readers.push(r);
        }
        match self.index.singleton(slot) {
            (0, _) => Evidence::Pending,
            (_, Some(Fact::Publish(_, Datum::Value(v)))) => Evidence::One(v),
            _ => Evidence::Mixed,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).live(cell.slot),old(self).indexed(),ensures old(self).handoff(*final(self),owner,cell,result,out)))]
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
    pub(super) fn values(&self, slot: InventoryId) -> impl Iterator<Item = Value> + '_ {
        self.index.column(slot, 0).filter_map(|f| match f {
            Fact::Publish(_, Datum::Value(v)) => Some(v),
            _ => None,
        })
    }

    #[cfg(test)]
    pub(super) fn descriptors(&self, slot: InventoryId) -> Vec<(Part, Property)> {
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
