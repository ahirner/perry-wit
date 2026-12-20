use crate::order::{Order, least};
verus! {
impl Order for Absence {
    open spec fn le(self, other: Self) -> bool {
        &&& null(Some(self)) ==> null(Some(other))
        &&& undefined(Some(self)) ==> undefined(Some(other))
    }
    open spec fn level(self) -> nat { if self == Self::Both { 1 } else { 0 } }
    proof fn ordered(self, b: Self, d: Self) {}
}
pub open spec fn selected(a: Absence, test: Absence, truth: bool, out: Option<Absence>) -> bool {
    &&& null(out) == (null(Some(a)) && null(Some(test)) == truth)
    &&& undefined(out) == (undefined(Some(a)) && undefined(Some(test)) == truth)
}
pub proof fn union(a: Option<Absence>, b: Option<Absence>, r: Option<Absence>)
    requires least(a, b, r),
    ensures null(r) == (null(a) || null(b)), undefined(r) == (undefined(a) || undefined(b)),
{
    if !null(a) && !null(b) { assert(a.le(Some(Absence::Undefined))); }
    if !undefined(a) && !undefined(b) { assert(a.le(Some(Absence::Null))); }
}
pub open spec fn null(a: Option<Absence>) -> bool {
    matches!(a, Some(Absence::Both|Absence::Null))
}
pub open spec fn undefined(a: Option<Absence>) -> bool {
    matches!(a, Some(Absence::Both|Absence::Undefined))
}
}
