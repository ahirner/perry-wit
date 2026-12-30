use crate::{adapters::{before, items}, algebra::scalar, form::{Content, admits, alternatives, canonical, held, keeps, kind_of, single}, law::Order};
verus! {
broadcast use crate::form::laws::lists;
pub(super) open spec fn merges(s: Seq<Ty>, from: Seq<Ty>, z: Seq<Ty>) -> bool { canonical(z) && forall |v: Content| #[trigger] held(z, v) == (held(s, v) || held(from, v)) }
/// The item is unknown only if the type has no value yet.
pub(super) open spec fn reads(kind: TyKind, slot: Option<Ty>, item: Item) -> bool {
    match slot { Some(ty) => item == Item::Slot(ty), None => !(item is Slot) && (kind is Union ==> item is Boxed) && (item is Unknown ==> kind matches (TyKind::Bottom | TyKind::Never | TyKind::Open)) }
}
impl Merged {
    spec fn valid(&self) -> bool { scalar(self.number) && scalar(self.boolean) && scalar(self.string) }
    spec fn holds(&self, v: Content) -> bool {
        ||| admits(self.number, v) || admits(self.boolean, v) || admits(self.string, v)
        ||| self.regex matches Some(s) && v matches Content::Regex(r) && r.le(s)
        ||| self.caught matches Some(r) && v matches Content::Caught(w) && admits(r, *w)
    }
    spec fn absorbs(&self, before: &Self, ty: Ty, taken: bool) -> bool { forall |v: Content| before.holds(v) || taken && admits(ty, v) ==> #[trigger] self.holds(v) }
}
/// The first `n` members are among the `kept` ones or merged.
spec fn reducing(from: Seq<Ty>, now: Seq<Ty>, n: int, kept: int, merged: Merged) -> bool {
    &&& 0 <= kept <= n <= now.len() == from.len() && from.take(n).len() == n && canonical(now.take(kept)) && merged.valid()
    &&& forall |j: int| n <= j < now.len() ==> #[trigger] now[j] == from[j]
    &&& forall |j: int, k: int| 0 <= j < kept && n <= k < now.len() ==> #[trigger] now[j] == #[trigger] now[k] || before(now[j], now[k])
    &&& forall |v: Content| #[trigger] held(from.take(n), v) ==> held(now.take(kept), v) || merged.holds(v)
    &&& forall |v: Content| #[trigger] held(now.take(kept), v) ==> held(from.take(n), v)
}
}
