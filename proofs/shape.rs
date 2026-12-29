use crate::law::{Order, least};
verus! {
impl Order for RegexShape {
    open spec fn le(self, b: Self) -> bool { (b.global is None || self.global == b.global) && (b.captures is None || self.captures == b.captures) }
    proof fn ordered(self, b: Self, c: Self) {}
}
}
