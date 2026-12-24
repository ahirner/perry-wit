verus! {
use crate::adapters::{Content, accepts, admits, enumerated, within};
broadcast use { crate::adapters::slot_types, crate::adapters::array_slots, crate::adapters::checks };
/// Whatever passes the check of a slot fits the slot.
pub(super) open spec fn passes(slot: Ty, value: Ty, out: Ty) -> bool {
    within(slot, out) && forall |v: Content| admits(value, v) && accepts(slot, v) ==> #[trigger] admits(out, v)
}
/// The slot admits whatever it held and whatever reaches it. Two known sets of functions make another one.
pub(super) open spec fn stores(slot: Ty, value: Ty, out: Ty) -> bool {
    within(slot, out) && within(value, out) && (enumerated(slot) && enumerated(value) ==> enumerated(out))
}
}
