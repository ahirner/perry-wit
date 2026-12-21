use crate::order::Order;
verus! {
impl Fact {
    pub(super) open spec fn wide(self) -> bool {
        self is Numeric || (self matches Fact::Integer(i) && i.domain().0 == 64)
    }
}
partial_order!(Range, open(crate) self <= r {
    self is Bottom || r is Unknown || ((self, r) matches (Self::Bounds(a), Self::Bounds(b)) && a.inside(b))
});
impl Range {
    pub(crate) open spec fn hull(self, other: Self) -> Self {
        match (self, other) { (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Bounds(a), Self::Bounds(b)) => Self::Bounds(a.span(b)), _ => Self::Unknown }
    }
    pub(crate) broadcast proof fn least_hull(self, other: Self, j: Self)
        requires #[trigger] crate::order::least(self, other, j) ensures j == self.hull(other)
    { assert(self.le(self.hull(other)) && other.le(self.hull(other))); }
}
}
