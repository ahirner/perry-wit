use crate::{algebra::grouped, adapters::{before, form, items, ordered}, law::Order, form::{Content, admits, all_known, named, plain, any, alternatives, canonical, carried, fits, gathers, holds_all, known, lists, nameable, single, vacant, within}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, crate::law::dominated, crate::law::reflexive, laws::grown, laws::taken };
use laws::inserted;
/// The type admits exactly the values of the members.
pub(super) open spec fn spans(members: Seq<Ty>, ty: Ty) -> bool {
    ty != Ty::BOTTOM && (named(members) ==> known(ty)) && forall |v: Content| #![trigger any(members, v)] #![trigger admits(ty, v)] any(members, v) == admits(ty, v)
}
/// The list has every value of the first types, and no others.
spec fn flattens(from: Seq<Ty>, n: int, flat: Seq<Ty>) -> bool {
    &&& canonical(flat) && (all_known(from) ==> named(flat))
    &&& forall |i: int| 0 <= i < n ==> carried(alternatives(#[trigger] from[i]), flat)
    &&& forall |v: Content| #[trigger] any(flat, v) ==> exists |i: int| 0 <= i < n && admits(#[trigger] from[i], v)
}
/// Every value of the members is one of the type, which names no other object.
pub(super) open spec fn reduces(members: Seq<Ty>, ty: Ty) -> bool {
    &&& ty != Ty::BOTTOM && (named(members) ==> known(ty)) && forall |v: Content| #![trigger any(members, v)] #![trigger admits(ty, v)] any(members, v) ==> admits(ty, v)
    &&& lists(ty) ==> forall |v: Content| #[trigger] admits(ty, v) && nameable(v) ==> any(members, v)
}
/// A type replaces the union only if it is a member that admits every value, or if there are more than 256 members and one is neither a function nor an absence. Otherwise the members keep every value and name no other object.
spec fn merges(from: Seq<Ty>, now: Seq<Ty>, whole: Option<Ty>) -> bool {
    match whole {
        Some(ty) => !named(from) && (ty == Ty::OPEN || ty == Ty::DYNAMIC) && (from.contains(ty) || ty == Ty::DYNAMIC && from.len() > 256),
        None => canonical(now) && carried(from, now) && (named(from) ==> named(now)) && forall |v: Content| #[trigger] any(now, v) && nameable(v) ==> any(from, v),
    }
}
/// An item comes from the slot, if there is one. It is unknown only if the type has no value or layout yet or admits every value.
pub(super) open spec fn reads(t: &TypeTable, ty: Ty, slot: Option<Ty>, item: Item) -> bool {
    match item {
        Item::Slot(from) => slot == Some(from),
        Item::Boxed => slot is None,
        Item::Builtin => slot is None && !(t.look(ty) is Union),
        Item::Unknown => slot is None && t.now(ty) != Ty::DYNAMIC && (t.look(ty) is Bottom || vacant(t.now(ty)) || forall |v: Content| #[trigger] admits(t.now(ty), v)),
    }
}
impl Merged {
    spec fn valid(&self) -> bool { grouped(self.number, ValueKind::Number) && grouped(self.boolean, ValueKind::Boolean) && grouped(self.string, ValueKind::String) }
    spec fn empty(&self) -> bool { self.number == Ty::NEVER && self.boolean == Ty::NEVER && self.string == Ty::NEVER && self.regex is None && self.caught is None }
    spec fn holds(&self, v: Content) -> bool {
        ||| fits(self.number, v) || fits(self.boolean, v) || fits(self.string, v)
        ||| self.regex matches Some(s) && v matches Content::Regex(global, captures) && (RegexShape { global: Some(global), captures: Some(captures) }).le(s)
        ||| self.caught matches Some(r) && v matches Content::Caught(w) && admits(r, *w)
    }
    spec fn adds(&self, before: &Self, ty: Ty, taken: bool) -> bool {
        &&& forall |v: Content| before.holds(v) || taken && fits(ty, v) ==> #[trigger] self.holds(v)
        &&& plain(ty) ==> !taken
        &&& !taken ==> *self == *before && !(form::<TyKind>(ty) is Regex || form::<TyKind>(ty) is Caught)
    }
}
/// The members before `i` are among the first `kept` ones or merged.
spec fn reducing(from: Seq<Ty>, now: Seq<Ty>, i: int, kept: int, merged: Merged) -> bool {
    &&& 0 <= kept <= i <= now.len() == from.len() && canonical(now.take(kept)) && merged.valid()
    &&& forall |j: int| i <= j < now.len() ==> #[trigger] now[j] == from[j]
    &&& forall |j: int, k: int| 0 <= j < kept && i <= k < now.len() ==> #[trigger] now[j] == #[trigger] now[k] || before(now[j], now[k])
    &&& forall |j: int, v: Content| 0 <= j < i && #[trigger] fits(from[j], v) ==> any(now.take(kept), v) || merged.holds(v)
    &&& forall |v: Content| #[trigger] any(now.take(kept), v) ==> any(from, v)
    &&& named(from) ==> named(now.take(kept)) && merged.empty()
}
pub(crate) mod laws {
    use super::*;
    pub(crate) open spec fn inserted(s: Seq<Ty>, z: Seq<Ty>, ty: Ty) -> bool { z == s && s.contains(ty) || exists |i: int| 0 <= i <= s.len() && z == #[trigger] s.insert(i, ty) }
    pub(crate) broadcast proof fn grown(s: Seq<Ty>, z: Seq<Ty>, ty: Ty)
        requires #[trigger] inserted(s, z, ty), canonical(s), single(ty), ordered(z),
        ensures canonical(z), forall |v: Content| #[trigger] any(z, v) == (any(s, v) || fits(ty, v)), carried(s, z), named(s) && plain(ty) ==> named(z),
    {
        let i = if s.contains(ty) && z == s { s.index_of(ty) } else { choose |i: int| 0 <= i <= s.len() && z == #[trigger] s.insert(i, ty) };
        assert(z[i] == ty);
        if z != s {
            assert forall |j: int| 0 <= j < s.len() implies #[trigger] s[j] == z[if j < i { j } else { j + 1 }] by {}
            assert forall |j: int| 0 <= j < z.len() && j != i implies #[trigger] z[j] == s[if j < i { j } else { j - 1 }] by {}
        }
    }
    pub(crate) broadcast proof fn taken(s: Seq<Ty>, n: int, ty: Ty, v: Content)
        requires #[trigger] s.take(n).contains(ty), 0 <= n <= s.len(), #[trigger] fits(ty, v),
        ensures any(s.take(n), v),
    { let i = s.take(n).index_of(ty); assert(s.take(n)[i] == ty); }
}
}
