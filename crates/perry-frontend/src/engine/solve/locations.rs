use super::{Fact, Facts, LocId, Ty, TypeTable, Value};
use crate::engine::types::IdxVec;
#[cfg(not(verus_keep_ghost))]
use {super::Provenance, crate::engine::types::LocationSpan};

/// What every slot of a variable, a field or a result holds. Only this module changes its type.
#[derive(Default)]
pub(super) struct Locations {
    rows: IdxVec<LocId, Value>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Facts {
    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).has(loc), ensures final(self).grows(old(self), final(types).objects.outgrown@, loc, value), changed || TyKind::same(old(self).held(loc), final(self).held(loc)), changed ==> final(self).marked@.contains(Fact::Storage(loc)), old(self).marked@.subset_of(final(self).marked@)))]
    pub(super) fn write(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) -> bool {
        let changed = self.join(types, loc, value);
        if changed {
            self.mark(Fact::Storage(loc));
        }
        changed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).has(loc), ensures final(self).grows(old(self), final(types).objects.outgrown@, loc, value), changed || TyKind::same(old(self).held(loc), final(self).held(loc)), final(self).marked == old(self).marked))]
    pub(super) fn join(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) -> bool {
        let current = self.values.rows[loc].ty;
        let next = types.grow(current, value);
        self.values.rows[loc].ty = next;
        next != types.canonical(current)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed => requires old(self).has(loc), ensures changed == (old(self).held(loc) == Ty::BOTTOM), final(self).changes_only(old(self), loc), final(self).held(loc) == if changed { value } else { old(self).held(loc) }))]
    pub(super) fn settle(&mut self, loc: LocId, value: Ty) -> bool {
        if self.values.rows[loc].ty != Ty::BOTTOM {
            return false;
        }
        self.set(loc, value);
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).has(loc), ensures final(self).changes_only(old(self), loc), final(self).held(loc) == value, old(self).held(loc) == value || final(self).marked@.contains(Fact::Storage(loc))))]
    pub(super) fn set(&mut self, loc: LocId, value: Ty) {
        if self.values.rows[loc].ty != value {
            self.values.rows[loc].ty = value;
            self.mark(Fact::Storage(loc));
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Locations {
    pub(super) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn push(&mut self, initial: Ty) -> LocId {
        self.rows.push(Value::pending(initial))
    }

    pub(super) fn append(&mut self, initial: impl ExactSizeIterator<Item = Ty>) -> LocationSpan {
        self.rows.append_locations(initial.map(Value::pending))
    }

    pub(super) fn trace(&mut self, loc: LocId, origin: Provenance) {
        self.rows[loc].origin = origin;
    }

    pub(super) fn types(&self, types: &TypeTable) -> IdxVec<LocId, Ty> {
        self.rows.map(|value| types.canonical(value.ty))
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::ops::Index<LocId> for Locations {
    type Output = Value;

    fn index(&self, loc: LocId) -> &Value {
        &self.rows[loc]
    }
}
