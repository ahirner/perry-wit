verus! {
use crate::{adapters::{form, items, layout}, form::{Content, TyKind, accepts, admits, any, alternatives, calls, enumerated, fits, identified, known, refers, within}};
broadcast use { crate::adapters::sound, crate::form::laws::lists };
/// Whatever passes the check of a slot fits the slot.
pub(super) open spec fn passes(slot: Ty, value: Ty, out: Ty) -> bool {
    within(slot, out) && forall |v: Content| admits(value, v) && accepts(slot, v) ==> #[trigger] admits(out, v)
}
/// The slot admits whatever it held and whatever reaches it. Two known sets of functions make another one.
pub(super) open spec fn stores(slot: Ty, value: Ty, out: Ty) -> bool {
    within(slot, out) && within(value, out) && (enumerated(slot) && enumerated(value) ==> enumerated(out))
}
}
