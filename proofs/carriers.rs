verus! {
broadcast use { crate::law::order, Integer::wraps };
impl Fact {
    /// A value enters another register only if that register holds its whole range.
    pub(super) open spec fn keeps(self, range: Range, out: Self) -> bool { out matches Self::Integer(r) ==> self is Bottom || self == out || range.le(Range::Bounds(r.limits())) }
}
}
