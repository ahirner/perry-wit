use crate::{adapters::{Kind, form, items, props}, algebra::settles, form::{Content, admits, any, alternatives, distinct, fits, gathers, holds_all, identified, joins, known, within}, records::carries};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, laws::later, laws::chained, laws::unchanged, laws::queued, laws::scalar };
pub(crate) use laws::stores;
use laws::boxed;
/// Two layouts that one object can have.
pub(super) open spec fn of_one_object(a: TyKind, b: TyKind) -> bool {
    a.sound() && b.sound() && match (a, b) {
        (TyKind::Object { .. }, TyKind::Object { .. }) | (TyKind::Promise(..), TyKind::Promise(..)) => true,
        (TyKind::Collection { class: b, slots: x }, TyKind::Collection { class: c, slots: y }) => b == c && items(x).len() == items(y).len(),
        (TyKind::Instance { class: a, .. }, TyKind::Instance { class: b, .. }) => a == b,
        _ => a is Bottom || b is Bottom || a.lists() && b.lists(),
    }
}
pub(super) open spec fn pairwise(list: Seq<Ty>, x: Seq<Ty>, y: Seq<Ty>, n: int) -> bool { n <= x.len() && n <= y.len() && forall |i: int| #![trigger x[i]] #![trigger y[i]] 0 <= i < n ==> stores(list, x[i], y[i]) }
pub(super) open spec fn all_stored(list: Seq<Ty>, x: Seq<Ty>, n: int, y: Ty) -> bool { forall |i: int| 0 <= i < n ==> stores(list, #[trigger] x[i], y) }
/// Each slot of the second layout holds what the first layout has in that place.
pub(crate) open spec fn widens(list: Seq<Ty>, a: TyKind, j: TyKind) -> bool {
    match (a, j) {
        (TyKind::Array(x), TyKind::Array(y)) => stores(list, x, y),
        (TyKind::Tuple(x), TyKind::Array(y)) => all_stored(list, items(x), items(x).len() as int, y),
        (TyKind::Tuple(x), TyKind::Tuple(y)) => pairwise(list, items(x), items(y), items(x).len() as int) && items(x).len() == items(y).len(),
        (TyKind::Collection { class: b, slots: x }, TyKind::Collection { class: c, slots: y }) => b == c && pairwise(list, items(x), items(y), items(x).len() as int) && items(x).len() == items(y).len(),
        (TyKind::Promise(x, r), TyKind::Promise(y, q)) => stores(list, x, y) && within(r, q),
        (TyKind::Object { props: x, index: i }, TyKind::Object { props: y, index: k }) =>
            carries(list, props(x), props(y)) && (i matches Some(e) ==> k matches Some(f) && stores(list, e, f)),
        (TyKind::Instance { class: b, fields: x }, TyKind::Instance { class: c, fields: y }) => b == c && carries(list, props(x), props(y)),
        _ => a is Bottom || a == j,
    }
}
pub(crate) mod laws {
    use super::*;
    /// A list of boxed types has every object and function of the type.
    pub(crate) open spec fn boxed(list: Seq<Ty>, ty: Ty) -> bool {
        ty == Ty::DYNAMIC || forall |v: Content| #[trigger] admits(ty, v) && identified(v) ==> exists |i: int| 0 <= i < list.len() && #[trigger] list[i] != Ty::DYNAMIC && admits(list[i], v)
    }
    /// A slot holds what it held before, boxed if the slot became dynamic.
    pub(crate) open spec fn stores(list: Seq<Ty>, x: Ty, y: Ty) -> bool { within(x, y) && (y == Ty::DYNAMIC ==> boxed(list, x)) }
    pub(crate) broadcast proof fn later(a: Seq<Ty>, b: Seq<Ty>, x: Ty, y: Ty)
        requires #[trigger] a.is_prefix_of(b), #[trigger] stores(a, x, y),
        ensures stores(b, x, y),
    {
        if y == Ty::DYNAMIC && x != Ty::DYNAMIC {
            assert forall |v: Content| #[trigger] admits(x, v) && identified(v) implies exists |i: int| 0 <= i < b.len() && #[trigger] b[i] != Ty::DYNAMIC && admits(b[i], v) by {
                let i = choose |i: int| 0 <= i < a.len() && #[trigger] a[i] != Ty::DYNAMIC && admits(a[i], v);
                assert(b[i] == a[i]);
            }
        }
    }
    pub(crate) broadcast proof fn chained(list: Seq<Ty>, x: Ty, y: Ty, z: Ty)
        requires #[trigger] stores(list, x, y), #[trigger] stores(list, y, z),
        ensures stores(list, x, z),
    {}
    pub(crate) broadcast proof fn unchanged(list: Seq<Ty>, x: Ty) ensures #[trigger] stores(list, x, x) {}
    pub(crate) broadcast proof fn queued(list: Seq<Ty>, x: Ty) requires x != Ty::DYNAMIC, ensures #![trigger list.push(x)] boxed(list.push(x), x) { assert(list.push(x)[list.len() as int] == x); }
    pub(crate) broadcast proof fn scalar(list: Seq<Ty>, x: Ty)
        requires !form::<TyKind>(x).refers(),
        ensures #[trigger] boxed(list, x),
    {}
}
}
