use super::{Ty, TypeTable, fields::with_absences};

/// The type of a slot that holds values of both types.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures old(types).grows(final(types)), stores(slot, value, out)))]
pub(in crate::engine) fn field_storage(types: &mut TypeTable, slot: Ty, value: Ty) -> Ty {
    if value == Ty::BOTTOM || slot == value || slot == Ty::DYNAMIC {
        return slot;
    }
    if slot == Ty::BOTTOM {
        return value;
    }
    if types.kind(slot).is_array() && types.kind(value).is_array() {
        return slot;
    }
    let current = types.contents(slot);
    let incoming = types.contents(value);
    let layout = if current.reference {
        with_absences(types, slot, incoming.absent)
    } else {
        slot
    };
    if types.covers_alternatives(layout, value) {
        layout
    } else if current.reference != incoming.reference || current.function || incoming.function {
        Ty::DYNAMIC
    } else {
        types.join(layout, value)
    }
}

/// The type of a slot once a value passes its check.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures passes(slot, _value, out)))]
pub(in crate::engine) fn placed(slot: Ty, _value: Ty) -> Ty {
    slot
}

/// The type that a slot takes when a value reaches it, or nothing if the slot keeps its type.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures old(types).grows(final(types)), stores(slot, value, out.unwrap_or(slot))))]
pub(in crate::engine) fn grown(
    types: &mut TypeTable,
    slot: Ty,
    value: Ty,
    recorded: bool,
) -> Option<Ty> {
    if recorded {
        Some(types.join(slot, value))
    } else {
        None
    }
}
