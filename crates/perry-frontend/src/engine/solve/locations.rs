use super::{Fact, Facts, LocId, TemplateId, Ty, TypeTable};
use crate::engine::types::{LocalAddress, LocalStorage};

impl LocalAddress {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
        ok == (self.owner == owner && self.storage == LocalStorage::Activation(i as u32) && i <= u32::MAX && i < old(slots).len()),
        final(slots)@ == if ok { old(slots)@.update(i as int, ty) } else { old(slots)@ }))]
    pub(super) fn initialize(self, owner: TemplateId, i: usize, slots: &mut [Ty], ty: Ty) -> bool {
        if self.owner != owner
            || !matches!(self.storage, LocalStorage::Activation(n) if n as usize == i)
            || i >= slots.len()
        {
            return false;
        }
        slots[i] = ty;
        true
    }
}

impl Facts {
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
