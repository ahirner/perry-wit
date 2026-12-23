use crate::law::{Order, least};
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive };
impl<T: Order> Order for Option<T> {
    open spec fn le(self, b: Self) -> bool { self matches Some(x) ==> b matches Some(y) && x.le(y) }
    proof fn ordered(self, b: Self, c: Self) {
        if let Some(x) = self { x.ordered(b.unwrap_or(x), c.unwrap_or(x)); }
    }
}
}
