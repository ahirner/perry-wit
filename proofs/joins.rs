use crate::{adapters::{Kind, form, items, props}, algebra::settles, form::{Content, admits, any, alternatives, distinct, fits, gathers, holds_all, identified, joins, known, within}, records::{carries, collects_fields}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, laws::later, laws::chained, laws::unchanged, laws::queued, laws::scalar };
pub(crate) use laws::stores;
use laws::boxed;
/// Two layouts that one object can have.
pub(super) open spec fn of_one_object(a: Layout, b: Layout) -> bool {
    TyKind::Layout(a).sound() && TyKind::Layout(b).sound() && match (a, b) {
        (Layout::Record(_) | Layout::Dictionary(_), Layout::Record(_) | Layout::Dictionary(_)) | (Layout::Promise(..), Layout::Promise(..)) => true,
        (Layout::Collection { class: b, slots: x }, Layout::Collection { class: c, slots: y }) => b == c && items(x).len() == items(y).len(),
        (Layout::Instance { class: a, .. }, Layout::Instance { class: b, .. }) => a == b,
        _ => a.lists() && b.lists(),
    }
}
pub(super) open spec fn pairwise(list: Seq<Ty>, x: Seq<Ty>, y: Seq<Ty>, n: int) -> bool { n <= x.len() && n <= y.len() && forall |i: int| #![trigger x[i]] #![trigger y[i]] 0 <= i < n ==> stores(list, x[i], y[i]) }
pub(super) open spec fn all_stored(list: Seq<Ty>, x: Seq<Ty>, n: int, y: Ty) -> bool { forall |i: int| 0 <= i < n ==> stores(list, #[trigger] x[i], y) }
/// Each slot of the second layout holds what the first layout has in that place.
pub(crate) open spec fn widens(list: Seq<Ty>, a: Layout, j: Layout) -> bool {
    match (a, j) {
        (Layout::Array(x), Layout::Array(y)) => stores(list, x, y),
        (Layout::Tuple(x), Layout::Array(y)) => all_stored(list, items(x), items(x).len() as int, y),
        (Layout::Tuple(x), Layout::Tuple(y)) => pairwise(list, items(x), items(y), items(x).len() as int) && items(x).len() == items(y).len(),
        (Layout::Collection { class: b, slots: x }, Layout::Collection { class: c, slots: y }) => b == c && pairwise(list, items(x), items(y), items(x).len() as int) && items(x).len() == items(y).len(),
        (Layout::Promise(x, r), Layout::Promise(y, q)) => stores(list, x, y) && within(r, q),
        (Layout::Record(x), Layout::Record(y)) => carries(list, props(x), props(y)),
        (Layout::Record(x), Layout::Dictionary(y)) => collects_fields(list, props(x), props(x).len() as int, y),
        (Layout::Dictionary(x), Layout::Dictionary(y)) => stores(list, x, y),
        (Layout::Instance { class: b, fields: x }, Layout::Instance { class: c, fields: y }) => b == c && carries(list, props(x), props(y)),
        _ => a == j,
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
