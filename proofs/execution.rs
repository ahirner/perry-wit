use crate::order::Order;
verus! {
pub(crate) open spec fn phase(e: Execution) -> Delivery {
    if e == Execution::Initial { Delivery::Immediate } else { Delivery::Queued }
}

pub(crate) open spec fn visible(d: Delivery, e: Execution) -> bool {
    d == Delivery::Immediate || (d != Delivery::Never && e != Execution::Initial)
}

pub(crate) open spec fn delivered(old: Delivery, e: Execution, new: Delivery, changed: bool) -> bool {
    &&& crate::order::advanced(old, phase(e), new, changed)
    &&& new.le(Delivery::Queued) <==> (old.le(Delivery::Queued) && e != Execution::Initial)
    &&& new != Delivery::Never
}

impl Order for Delivery {
    open(crate) spec fn le(self, b: Self) -> bool { self.level() <= b.level() }
    open(crate) spec fn level(self) -> nat { match self { Self::Never => 0, Self::Queued => 1, Self::Immediate => 2 } }
    proof fn ordered(self, b: Self, d: Self) {}
}
}
