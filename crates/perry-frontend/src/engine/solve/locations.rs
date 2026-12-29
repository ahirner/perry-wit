use super::{Fact, Facts, LocId, Ty, TypeTable};

/// What the slots of variables and results hold. Only this module changes their types.
impl Facts {
    pub(super) fn write(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) -> bool {
        let changed = self.join(types, loc, value);
        if changed {
            self.mark(Fact::Storage(loc));
        }
        changed
    }

    pub(super) fn join(&mut self, types: &mut TypeTable, loc: LocId, value: Ty) -> bool {
        let current = self.values[loc];
        let next = types.grow(current, value);
        self.values[loc] = next;
        next != types.canonical(current)
    }

    pub(super) fn settle(&mut self, loc: LocId, value: Ty) -> bool {
        if self.values[loc] != Ty::BOTTOM {
            return false;
        }
        self.set(loc, value);
        true
    }

    pub(super) fn set(&mut self, loc: LocId, value: Ty) {
        if self.values[loc] != value {
            self.values[loc] = value;
            self.mark(Fact::Storage(loc));
        }
    }
}
