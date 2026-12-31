verus! {
broadcast use { crate::law::order, Integer::wraps };
impl Order for Width {
    open(crate) spec fn le(self, b: Self) -> bool {
        match (self, b) { (_, Self::Mixed) => true, (Self::Fixed(x), Self::Fixed(y)) => x.limits().le(y.limits()), _ => false }
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
impl Order for Demand {
    open(crate) spec fn le(self, b: Self) -> bool {
        self is None || b is Original || (!(self is Original) && !(b is None) && (self is Observed ==> b is Observed) && self.requirement().le(b.requirement()))
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
impl Fact {
    /// A value enters another register only if that register holds its whole range.
    pub(super) open spec fn keeps(self, range: Range, out: Self) -> bool { out matches Self::Integer(r) ==> self is Bottom || self == out || range.le(Range::Bounds(r.limits())) }
}
}
