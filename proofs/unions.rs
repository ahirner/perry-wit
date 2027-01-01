use crate::{adapters::{before, items}, form::{Content, admits, alternatives, canonical, held, keeps, kind_of, single, widening}, law::Order};
verus! {
broadcast use { crate::form::laws::lists, crate::adapters::unique };
pub(super) open spec fn merges(s: Seq<Ty>, from: Seq<Ty>, z: Seq<Ty>) -> bool { canonical(z) && forall |v: Content| #[trigger] held(z, v) == (held(s, v) || held(from, v)) }
pub(super) open spec fn reads(kind: TyKind, slot: Option<Ty>, item: Item) -> bool {
    match slot { Some(ty) => item == Item::Slot(ty), None => !(item is Slot) && (kind is Union ==> item is Boxed) && (item is Unknown ==> kind matches (TyKind::Bottom | TyKind::Never | TyKind::Open)) }
}
pub(super) open spec fn listed(t: &TypeTable, ty: Ty, result: Option<Ty>) -> bool {
    match t.look(ty) {
        TyKind::Layout(Layout::Array(slot)) => result == Some(slot),
        TyKind::Layout(Layout::Tuple(span) | Layout::Sequence(span, _)) => {
            let slots = items(span);
            result matches Some(out) && out != Ty::BOTTOM && keeps(slots, seq![out]) &&
                (slots.len() == 1 && slots[0] != Ty::BOTTOM ==> out == t.now(slots[0]))
        },
        _ => result is None,
    }
}
impl Merged {
    spec fn valid(&self) -> bool { self.number.le(Ty::NUMBER) && self.boolean.le(Ty::BOOLEAN) && self.string.le(Ty::STRING) && !self.holds(Content::Undefined) }
    spec fn holds(&self, v: Content) -> bool {
        ||| admits(self.number, v) || admits(self.boolean, v) || admits(self.string, v)
        ||| self.regex matches Some(s) && v matches Content::Regex(r) && r.le(s)
        ||| self.caught matches Some(r) && v matches Content::Caught(w) && admits(r, *w)
    }
    spec fn absorbs(&self, before: &Self, ty: Ty, taken: bool) -> bool {
        &&& self.valid() && forall |v: Content| if before.holds(v) || taken && admits(ty, v) { self.holds(v) } else { #[trigger] self.holds(v) ==> widening(v) || self.holds(Content::Undefined) }
        &&& taken || admits(ty, Content::Undefined) || forall |v: Content| #[trigger] admits(ty, v) ==> !(widening(v) || v is Boolean || before.holds(v))
    }
}
spec fn reducing(from: Seq<Ty>, now: Seq<Ty>, n: int, kept: int, merged: Merged) -> bool {
    &&& 0 <= kept <= n <= now.len() == from.len() && from.take(n).len() == n && canonical(now.take(kept)) && merged.valid()
    &&& forall |j: int| n <= j < now.len() ==> #[trigger] now[j] == from[j]
    &&& forall |j: int, k: int| 0 <= j < kept && n <= k < now.len() ==> #[trigger] now[j] == #[trigger] now[k] || before(now[j], now[k])
    &&& forall |v: Content| #[trigger] held(from.take(n), v) ==> held(now.take(kept), v) || merged.holds(v)
    &&& forall |v: Content| #![trigger merged.holds(v)] #![trigger held(now.take(kept), v)] merged.holds(v) || held(now.take(kept), v) ==> held(from.take(n), v) || widening(v)
}
}
