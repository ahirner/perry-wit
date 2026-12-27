use crate::{adapters::{form, items}, form::{Content, admits, all_known, named, plain, any, alternatives, calls, fits, identified, single, canonical, covers, can_be, can_be_one, carried, holds_all, integral, joins, known, refers, runs, absent, nullish, vacant, within}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, laws::apart, laws::text_only };
pub(crate) use laws::{grouped, textual};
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
    /// A primitive other than a symbol.
    pub(crate) open spec fn textual(ty: Ty) -> bool { !form::<TyKind>(ty).refers() && !(form::<TyKind>(ty) is Symbol) }
    pub(crate) broadcast proof fn text_only(t: &TypeTable, ty: Ty, v: Content)
        requires forall |i: int| 0 <= i < alternatives(t.now(ty)).len() ==> textual(t.now(#[trigger] alternatives(t.now(ty))[i])), admits(ty, v),
        ensures #![trigger t.now(ty), admits(ty, v)] !(v is Symbol) && !identified(v),
    {
        broadcast use crate::adapters::follows;
        let members = alternatives(t.now(ty));
        assert(admits(t.now(ty), v));
        let i = choose |i: int| 0 <= i < members.len() && fits(#[trigger] members[i], v);
        assert(single(members[i]) ==> alternatives(members[i])[0] == members[i]);
        assert(admits(members[i], v));
        assert(admits(t.now(members[i]), v));
    }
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
