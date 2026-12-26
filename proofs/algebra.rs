use crate::{adapters::{form, items}, form::{Content, admits, all_known, named, plain, any, alternatives, calls, fits, canonical, carried, holds_all, integral, joins, known, refers, runs, absent, nullish, vacant, within}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists };
/// Without an answer, both types are present and differ.
pub(crate) open spec fn settles(a: Ty, b: Ty, out: Option<Ty>) -> bool {
    match out { Some(j) => joins(a, b, j), None => a != b && a != Ty::BOTTOM && b != Ty::BOTTOM && a != Ty::NEVER && b != Ty::NEVER }
}
pub(crate) open spec fn grouped(ty: Ty, kind: ValueKind) -> bool { ty == Ty::NEVER || form::<TyKind>(ty).scalar() == Some(kind) }
/// Scalars of one kind join to that kind, and two numbers or booleans always do.
pub(super) open spec fn regroups(a: Ty, b: Ty, out: Option<Ty>) -> bool {
    forall |k: ValueKind| (k is Number || k is Boolean || k is String) && #[trigger] grouped(a, k) && grouped(b, k) ==> match out { Some(j) => grouped(j, k), None => k is String }
}
}
