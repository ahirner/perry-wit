use crate::{adapters::{form, items}, form::{Content, admits, all_known, named, plain, any, alternatives, calls, fits, canonical, carried, holds_all, integral, joins, known, refers, runs, absent, nullish, vacant, within}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, laws::apart };
pub(crate) use laws::grouped;
/// Without an answer, both types are present and differ.
pub(crate) open spec fn settles(a: Ty, b: Ty, out: Option<Ty>) -> bool {
    match out { Some(j) => joins(a, b, j), None => a != b && a != Ty::BOTTOM && b != Ty::BOTTOM && a != Ty::NEVER && b != Ty::NEVER }
}
/// Scalars of one kind join to that kind, and two numbers or booleans always do. Strings join only if one has the values of both.
pub(super) open spec fn regroups(a: Ty, b: Ty, out: Option<Ty>) -> bool {
    forall |k: ValueKind| (k is Number || k is Boolean || k is String) && #[trigger] grouped(a, k) && grouped(b, k) ==> match out { Some(j) => grouped(j, k) && (k is String ==> within(j, a) || within(j, b)), None => k is String && !within(a, b) && !within(b, a) }
}
pub(crate) mod laws {
    use super::*;
    pub(crate) open spec fn grouped(ty: Ty, kind: ValueKind) -> bool { ty == Ty::NEVER || form::<TyKind>(ty).scalar() == Some(kind) }
    /// Neither of two string literals has the value of the other.
    pub(crate) broadcast proof fn apart(a: Ty, b: Ty)
        requires a != b, a != Ty::NEVER, a != Ty::STRING, b != Ty::STRING, #[trigger] grouped(a, ValueKind::String), #[trigger] grouped(b, ValueKind::String),
        ensures !within(a, b),
    {
        use crate::adapters::unique;
        broadcast use crate::adapters::built_in;
        if form::<TyKind>(a) == form::<TyKind>(b) { unique::<TyKind>(a, b); }
        if form::<TyKind>(a) == form::<TyKind>(Ty::STRING) { unique::<TyKind>(a, Ty::STRING); }
        if form::<TyKind>(b) == form::<TyKind>(Ty::STRING) { unique::<TyKind>(b, Ty::STRING); }
        if let TyKind::Literal(text) = form::<TyKind>(a) {
            assert(fits(alternatives(a)[0], Content::String(text)));
            assert(admits(a, Content::String(text)) && !admits(b, Content::String(text)));
        }
    }
}
}
