use crate::order::{Order, least};
verus! {
ranked_order!(Absence, open self <= other {
    &&& null(Some(self)) ==> null(Some(other))
    &&& undefined(Some(self)) ==> undefined(Some(other))
}, rank { if self == Self::Both { 1 } else { 0 } });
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
