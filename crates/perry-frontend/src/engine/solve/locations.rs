use super::{Fact, Facts, LocId, Ty, TypeTable};
use crate::engine::types::LocationSpan;

impl Facts {
    #[cfg_attr(verus_keep_ghost, verus_spec(span => requires old(self).values@.len() + slots <= u32::MAX,
        ensures span.fresh(old(self).values@.len(), slots as nat), final(self).values@ =~= old(self).values@ +
            Seq::new(slots as nat, |i: int| if i < params@.len() { params@[i] } else { Ty::BOTTOM })))]
    pub(super) fn activate(&mut self, mut params: Vec<Ty>, slots: usize) -> LocationSpan {
        params.resize(slots, Ty::BOTTOM);
        self.values.append_locations(params)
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
