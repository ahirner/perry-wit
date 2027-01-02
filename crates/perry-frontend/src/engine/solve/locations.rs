use super::{Fact, Facts, LocId, TemplateId, Ty, TypeTable};
use crate::engine::types::{LocalAddress, LocalStorage, LocationSpan};

impl Facts {
    pub(super) fn activate(&mut self, slots: usize) -> LocationSpan {
        self.values.append_locations(slots, Ty::BOTTOM)
    }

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
