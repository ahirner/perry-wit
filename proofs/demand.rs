use crate::law::{Order, least};
verus! {
impl Order for Width {
    open(crate) spec fn le(self, b: Self) -> bool {
        match (self, b) { (_, Self::Mixed) => true, (Self::Fixed(x), Self::Fixed(y)) => x.range().le(y.range()), _ => false }
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
impl Demand {
    pub(crate) open spec fn width(self) -> Option<Width> { match self { Self::Truncated(w) => Some(w), Self::Observed(w) => w, _ => None } }
}
impl Order for Demand {
    open(crate) spec fn le(self, b: Self) -> bool {
        self is None || b is Original || (!(self is Original) && !(b is None) && (self is Observed ==> b is Observed) && self.width().le(b.width()))
    }
    proof fn ordered(self, b: Self, c: Self) { self.width().ordered(b.width(), c.width()); }
}
}
