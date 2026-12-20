use crate::order::Order;
verus! {
impl Fact {
    pub(super) open spec fn wide(self) -> bool {
        self is Numeric || (self matches Fact::Integer(i) && i.domain().0 == 64)
    }
}
ranked_order!(Range, open(crate) self <= r {
    self is Bottom || r is Unknown
        || ((self, r) matches (Self::Bounds(a), Self::Bounds(b)) && a.inside(b))
}, rank {
    match self {
        Self::Bottom => 0,
        Self::Bounds(a) => (1 + (i128::MAX as int - a.lower) + (a.upper as int - i128::MIN)) as nat,
        Self::Unknown => (2 + 2 * (i128::MAX as int - i128::MIN)) as nat,
    }
});
}
