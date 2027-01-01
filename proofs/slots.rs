verus! {
use crate::form::{Content, admits, identified, refers, nullish, within};
pub(super) open spec fn passes(slot: Ty, value: Ty, out: Ty) -> bool {
    within(slot, out) && forall |v: Content| admits(value, v) && (value != Ty::DYNAMIC || slot == Ty::BOTTOM || slot == Ty::NEVER || nullish(slot) || admits(slot, v) || identified(v) && refers(slot)) ==> #[trigger] admits(out, v)
}
}
