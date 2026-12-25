use crate::{adapters::{form, items, layout}, form::{Content, admits, all_known, named, plain, any, alternatives, calls, fits, canonical, carried, holds_all, integral, joins, known, refers, vacant, within}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists };
/// Without an answer, both types are present and differ.
pub(crate) open spec fn settles(a: Ty, b: Ty, out: Option<Ty>) -> bool {
    match out { Some(j) => joins(a, b, j), None => a != b && a != Ty::BOTTOM && b != Ty::BOTTOM && a != Ty::NEVER && b != Ty::NEVER }
}
pub(crate) open spec fn grouped(ty: Ty, kind: ValueKind) -> bool { ty == Ty::NEVER || form::<TyKind>(ty).scalar() == Some(kind) }
/// Two numbers have a number as their answer, and two booleans a boolean.
pub(super) open spec fn regroups(a: Ty, b: Ty, out: Option<Ty>) -> bool {
    forall |k: ValueKind| (k is Number || k is Boolean) && #[trigger] grouped(a, k) && grouped(b, k) ==> out is Some && grouped(out.unwrap(), k)
}
}
