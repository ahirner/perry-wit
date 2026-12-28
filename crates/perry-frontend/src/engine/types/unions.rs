use super::{Ty, TyKind, TypeListId, TypeTable};
use perry_mir::join::Monotone;

#[cfg_attr(verus_keep_ghost, verus_spec(requires ordered(old(out)@), ensures ordered(final(out)@), final(out)@.to_set()==old(out)@.to_set().insert(ty)))]
pub(super) fn insert_type(out: &mut Vec<Ty>, ty: Ty) {
    if let Err(i) = out.binary_search(&ty) {
        out.insert(i, ty);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires ordered(old(out)@), ensures ordered(final(out)@), final(out)@.to_set()==old(out)@.to_set().union(items@.to_set())))]
pub(super) fn extend(out: &mut Vec<Ty>, items: &[Ty]) {
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ordered(out@),out@.to_set()==old(out)@.to_set().union(items@.take(i as int).to_set())))]
    for i in 0..items.len() {
        insert_type(out, items[i]);
        #[cfg(verus_keep_ghost)]
        proof_decl! { assert(items@.take(i+1)==items@.take(i as int).push(items@[i as int])); }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { assert(items@.take(items@.len() as int)==items@); }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(id => ensures final(self).atoms(id).to_set()==items@.to_set()))]
    pub(super) fn intern_alternatives(&mut self, items: &[Ty]) -> Ty {
        if items.is_empty() {
            return Ty::NEVER;
        }
        if items.len() == 1
            && !items[0].is_empty()
            && !matches!(self.kind(items[0]), TyKind::Union(_))
        {
            #[cfg(verus_keep_ghost)]
            proof_decl! { assert(items@ == seq![items@[0]]); }
            return items[0];
        }
        let span = self.type_list(items);
        self.intern_kind(TyKind::Union(span))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures ordered(final(out)@),final(out)@.to_set()==self.data.flatten(members@)))]
    fn flatten_into(&self, out: &mut Vec<Ty>, members: &[Ty]) {
        out.clear();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ordered(out@),out@.to_set()==self.data.flatten(members@.take(i as int))))]
        for i in 0..members.len() {
            extend(out, self.alternatives(&members[i]));
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(members@.take(i+1).drop_last()==members@.take(i as int));
                assert(members@.take(i+1).last()==members@[i as int]);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { assert(members@.take(members@.len() as int)==members@); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(id => ensures final(self).atoms(id).to_set()==old(self).data.flatten(members@)))]
    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = Vec::new();
        std::mem::swap(&mut flat, &mut self.scratch);
        self.flatten_into(&mut flat, members);
        let id = self.intern_alternatives(&flat);
        self.scratch = flat;
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(id => ensures final(self).atoms(id).to_set()==old(self).data.flatten(old(self).members(span))))]
    pub(crate) fn union_span(&mut self, span: TypeListId) -> Ty {
        let mut flat = Vec::new();
        std::mem::swap(&mut flat, &mut self.scratch);
        self.flatten_into(&mut flat, self.ty_slice(span));
        let id = self.intern_alternatives(&flat);
        self.scratch = flat;
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(id => ensures final(self).atoms(id).to_set()==old(self).atoms(a).to_set().union(old(self).atoms(b).to_set())))]
    pub(crate) fn join(&mut self, a: Ty, b: Ty) -> Ty {
        if a == b {
            return a;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            reveal_with_fuel(crate::adapters::TypeData::flatten,3);
            assert(seq![a,b].drop_last() == seq![a]);
            assert(seq![a].drop_last() == Seq::<Ty>::empty());
        }
        self.union(&[a, b])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.accepts_atom(self.atoms(wide),a)))]
    fn admits(&self, wide: Ty, a: Ty) -> bool {
        let options = self.alternatives(&wide);
        let item = self.kind(a).observation(a);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant forall |j:int| 0<=j<i ==> !self.admits_type(a,#[trigger] options@[j])))]
        for i in 0..options.len() {
            let b = options[i];
            if item.is_subset_of(self.kind(b).observation(b)) {
                return true;
            }
        }
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.includes(wide, narrow)))]
    pub(crate) fn covers_alternatives(&self, wide: Ty, narrow: Ty) -> bool {
        self.covers(wide, self.alternatives(&narrow))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.accepts(wide,inputs@)))]
    pub(super) fn covers(&self, wide: Ty, inputs: &[Ty]) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant forall |j:int| 0<=j<i ==> self.accepts_atom(self.atoms(wide),#[trigger] inputs@[j])))]
        for i in 0..inputs.len() {
            if !self.admits(wide, inputs[i]) {
                return false;
            }
        }
        true
    }
}
