use super::{Ty, TypeTable};

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures within(slot, out), forall |v: Content| admits(value, v) && (value != Ty::DYNAMIC || slot == Ty::BOTTOM || slot == Ty::NEVER || nullish(slot) || admits(slot, v) || identified(v) && refers(slot)) ==> #[trigger] admits(out, v)))]
pub(in crate::engine) fn placed(types: &mut TypeTable, slot: Ty, value: Ty) -> Ty {
    let checks = !types.is_vacant(slot) && !types.may_reference(slot);
    if value == Ty::DYNAMIC && checks {
        slot
    } else {
        types.grow(slot, value)
    }
}
