use super::{Fact, Facts, LocId, TemplateId, Ty, TypeTable};
use crate::engine::types::{LocalAddress, LocalStorage, LocationSpan};

impl Facts {
    #[cfg_attr(verus_keep_ghost, verus_spec(span => requires old(self).values@.len() + slots <= u32::MAX,
        ensures span.fresh(old(self).values@.len(), slots as nat), final(self).values@ =~= old(self).values@ + Seq::new(slots as nat, |_| Ty::BOTTOM)))]
    pub(super) fn activate(&mut self, slots: usize) -> LocationSpan {
        self.values.append_locations(slots, Ty::BOTTOM)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires forall |n: u32| #[trigger] span.address(n) matches Some(loc) ==> old(self).has(loc),
        ensures ok == (address.storage matches LocalStorage::Activation(n) && address.owner == owner && n == i && span.address(n) is Some),
            match span.address(i as u32) {
                Some(loc) if ok => final(self).changes_only(old(self), loc) && final(self).held(loc) == ty,
                _ => final(self).values@ == old(self).values@,
            }))]
    pub(super) fn bind(
        &mut self,
        span: LocationSpan,
        owner: TemplateId,
        i: usize,
        address: LocalAddress,
        ty: Ty,
    ) -> bool {
        let LocalStorage::Activation(n) = address.storage else {
            return false;
        };
        let Some(loc) = span.slot(n) else {
            return false;
        };
        if address.owner != owner || n as usize != i {
            return false;
        }
        self.values[loc] = ty;
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).has(loc), ensures final(self).grows(old(self), loc, value), final(self).tells(old(self), final(types), loc)))]
    pub(super) fn write(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) -> bool {
        let changed = self.join(types, loc, value);
        if changed {
            self.mark(Fact::Storage(loc));
        }
        changed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).has(loc), ensures final(self).grows(old(self), loc, value), changed == (final(self).held(loc) != final(types).now(old(self).held(loc)))))]
    pub(super) fn join(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) -> bool {
        let current = self.values[loc];
        let next = types.grow(current, value);
        self.values[loc] = next;
        next != types.canonical(current)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(settled => requires old(self).has(loc), ensures final(self).changes_only(old(self), loc), settled == (old(self).held(loc) == Ty::BOTTOM), final(self).held(loc) == if settled { value } else { old(self).held(loc) }, final(self).held(loc) != old(self).held(loc) ==> final(self).marked@.contains(Fact::Storage(loc))))]
    pub(super) fn settle(&mut self, loc: LocId, value: Ty) -> bool {
        if self.values[loc] != Ty::BOTTOM {
            return false;
        }
        self.set(loc, value);
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).has(loc), ensures final(self).changes_only(old(self), loc), final(self).held(loc) == value, value != old(self).held(loc) ==> final(self).marked@.contains(Fact::Storage(loc))))]
    pub(super) fn set(&mut self, loc: LocId, value: Ty) {
        if self.values[loc] != value {
            self.values[loc] = value;
            self.mark(Fact::Storage(loc));
        }
    }
}
