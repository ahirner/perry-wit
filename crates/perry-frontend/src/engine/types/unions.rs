use super::{Ty, TyKind, TypeTable};
#[cfg(verus_keep_ghost)]
use crate::join::Order;
use perry_mir::join::Monotone;

#[cfg_attr(verus_keep_ghost, verus_spec(requires ordered(old(out)@), ensures ordered(final(out)@), final(out)@.to_set()==old(out)@.to_set().union(items@.to_set())))]
pub(crate) fn extend(out: &mut Vec<Ty>, items: &[Ty]) {
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ordered(out@),out@.to_set()==old(out)@.to_set().union(items@.take(i as int).to_set())))]
    for i in 0..items.len() {
        let item = items[i];
        let (mut lo, mut hi) = (0, out.len());
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            lo<=hi<=out.len(),
            forall |j:int| 0<=j<lo ==> #[trigger] out@[j].0 < item.0,
            forall |j:int| hi<=j<out.len() ==> #[trigger] out@[j].0 >= item.0,
            decreases hi-lo))]
        while lo < hi {
            let k = lo + (hi - lo) / 2;
            if out[k].0 < item.0 {
                lo = k + 1;
            } else {
                hi = k;
            }
        }
        if lo == out.len() || out[lo].0 != item.0 {
            proof_decl! {
                assert(lo==out.len() || out@[lo as int].0>item.0);
                assert forall |j:int| lo<=j<out.len() implies #[trigger] out@[j].0>item.0 by {}
                inserts(out@,lo as int,item);
                assert(ordered(out@.insert(lo as int,item)));
            }
            out.insert(lo, item);
        }
    }
}

impl TypeTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
        final(self).atoms(out).to_set()==old(self).data.flatten(
            seq![item,if optional || declared is Undefined {Ty::VOID}else{Ty::NULL}])))]
    pub(super) fn wit_option(
        &mut self,
        item: Ty,
        optional: bool,
        declared: perry_mir::Absence,
    ) -> Ty {
        let states = if optional {
            perry_mir::Absence::Undefined
        } else {
            declared
        };
        let none = match states.prefer_null() {
            perry_mir::Absent::Null => Ty::NULL,
            _ => Ty::VOID,
        };
        self.union(&[item, none])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(id => ensures final(self).atoms(id).to_set()==items@.to_set()))]
    pub(super) fn intern_alternatives(&mut self, items: &[Ty]) -> Ty {
        if items.is_empty() {
            return Ty::NEVER;
        }
        if items.len() == 1
            && !items[0].is_empty()
            && !matches!(self.kind(items[0]), TyKind::Union(_))
        {
            proof_decl! { assert(items@ == seq![items@[0]]); }
            return items[0];
        }
        let span = self.type_list(items);
        self.intern_kind(TyKind::Union(span))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(id => ensures final(self).atoms(id).to_set()==old(self).data.flatten(members@)))]
    pub(crate) fn union(&mut self, members: &[Ty]) -> Ty {
        let mut flat = Vec::new();
        std::mem::swap(&mut flat, &mut self.scratch);
        flat.clear();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ordered(flat@),flat@.to_set()==self.data.flatten(members@.take(i as int))))]
        for i in 0..members.len() {
            extend(&mut flat, self.alternatives(&members[i]));
        }
        let id = self.intern_alternatives(&flat);
        self.scratch = flat;
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.accepts(wide,a)))]
    fn admits(&self, wide: Ty, a: Ty) -> bool {
        let options = self.alternatives(&wide);
        let item = self.kind(a).observation(a);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant forall |j:int| 0<=j<i ==> !self.bound(a).le(self.bound(#[trigger] options@[j]))))]
        for i in 0..options.len() {
            let b = options[i];
            if item.is_subset_of(self.kind(b).observation(b)) {
                return true;
            }
        }
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.includes(wide,inputs@,inputs@.len() as int)))]
    pub(crate) fn covers(&self, wide: Ty, inputs: &[Ty]) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.includes(wide,inputs@,i as int)))]
        for i in 0..inputs.len() {
            if !self.admits(wide, inputs[i]) {
                return false;
            }
        }
        true
    }
}
