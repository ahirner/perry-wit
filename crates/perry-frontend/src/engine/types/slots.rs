use super::{Ty, TypeTable};

/// The type of a slot once a value reaches it. A dynamic value passes a check first, which does
/// not tell objects apart. A slot that held only `null` or `undefined` checks nothing.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures passes(slot, value, out)))]
pub(in crate::engine) fn placed(types: &mut TypeTable, slot: Ty, value: Ty) -> Ty {
    let checks = !types.is_nullish_only(slot) && !types.contents(slot).reference;
    if value == Ty::DYNAMIC && checks || types.covers_alternatives(slot, value) {
        slot
    } else {
        types.join(slot, value)
    }
}
