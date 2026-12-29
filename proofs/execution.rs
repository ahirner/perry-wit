use crate::law::{Order, least};
verus! {
impl Order for Delivery {
    open(crate) spec fn le(self, b: Self) -> bool { self is Never || b is Immediate || self == b }
    proof fn ordered(self, b: Self, c: Self) {}
}
pub(crate) open spec fn due(e: Execution) -> Delivery { if e is Initial { Delivery::Immediate } else { Delivery::Queued } }
}
