verus! {
use crate::{form::{Content, TyKind, accepts, admits, nullish, within}};
broadcast use { crate::adapters::sound, crate::form::laws::lists };
/// Whatever passes the check of a slot fits the slot. A slot that held only `null` or `undefined` checks nothing.
pub(super) open spec fn passes(slot: Ty, value: Ty, out: Ty) -> bool {
    within(slot, out) && forall |v: Content| admits(value, v) && (nullish(slot) || accepts(slot, v)) ==> #[trigger] admits(out, v)
}
}
