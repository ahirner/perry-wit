use crate::order::*;
verus! {
impl Fact {
    pub(super) open spec fn wide(self) -> bool {
        self is Numeric || (self matches Fact::Integer(i) && i.domain().0 == 64)
    }
}
impl Order for Range {
    open(crate) spec fn le(self, r: Self) -> bool {
        match (self,r) {
            (Self::Bottom, _) | (_,Self::Unknown) => true,
            (Self::Bounds(a), Self::Bounds(b)) => a.inside(b),
            _ => false,
        }
    }
    open(crate) spec fn level(self) -> nat {
        match self {
            Self::Bottom => 0,
            Self::Bounds(a) => (1 + (i128::MAX as int - a.lower) + (a.upper as int - i128::MIN)) as nat,
            Self::Unknown => (2 + 2 * (i128::MAX as int - i128::MIN)) as nat,
        }
    }
    proof fn ordered(self, r: Self, t: Self) {}
}
}
