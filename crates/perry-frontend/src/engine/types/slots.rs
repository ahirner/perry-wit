use super::{Ty, TypeTable};

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures passes(slot, value, out)))]
pub(in crate::engine) fn placed(types: &mut TypeTable, slot: Ty, value: Ty) -> Ty {
    let checks = !types.is_vacant(slot) && !types.may_reference(slot);
    if value == Ty::DYNAMIC && checks {
        slot
    } else {
        types.grow(slot, value)
    }
}
