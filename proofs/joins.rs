use crate::{adapters::{Kind, ObjectProp, PropertiesId, items, props}, form::{Content, admits, held, identified, joins, kind_of, within}, records::carries};
verus! {
broadcast use { crate::form::laws::lists, laws::queued };
pub(crate) use laws::{stores, stores_all, types};
use laws::boxed;
/// The layout without what its slots hold. Objects can become one if they agree on it.
spec fn frame(l: Layout) -> Layout {
    match l {
        Layout::Array(_) | Layout::Tuple(_) => Layout::Array(Ty::NEVER),
        Layout::Record(_) | Layout::Dictionary(_) => Layout::Dictionary(Ty::NEVER),
        Layout::Collection { class, .. } => Layout::Collection { class, slots: TypeListId(0) },
        Layout::Instance { class, .. } => Layout::Instance { class, fields: PropertiesId(0) },
        Layout::Promise(..) => Layout::Promise(Ty::NEVER, Ty::NEVER),
        _ => l,
    }
}
spec fn slots(l: Layout) -> Seq<Ty> {
    match l {
        Layout::Array(ty) | Layout::Dictionary(ty) | Layout::Promise(ty, _) => seq![ty],
        Layout::Tuple(list) | Layout::Collection { slots: list, .. } => items(list),
        Layout::Record(list) | Layout::Instance { fields: list, .. } => types(list),
        _ => seq![],
    }
}
spec fn each(list: Seq<Ty>, x: Seq<Ty>, y: Seq<Ty>) -> bool { x.len() == y.len() && forall |i: int| #![trigger x[i]] #![trigger y[i]] 0 <= i < x.len() ==> stores(list, x[i], y[i]) }
pub(super) closed spec fn of_one_object(a: Layout, b: Layout) -> bool {
    TyKind::Layout(a).sound() && TyKind::Layout(b).sound() && !(a is Function) && frame(a) == frame(b) && (a is Collection ==> slots(a).len() == slots(b).len())
}
/// Each slot of the second layout holds what the first layout has in that place.
pub(super) closed spec fn widens(list: Seq<Ty>, a: Layout, j: Layout) -> bool {
    frame(a) == frame(j) && match (a, j) {
        (_, Layout::Array(y) | Layout::Dictionary(y)) => stores_all(list, slots(a), y),
        (Layout::Record(p), Layout::Record(q)) | (Layout::Instance { fields: p, .. }, Layout::Instance { fields: q, .. }) => carries(list, props(p), props(q)),
        (Layout::Array(_) | Layout::Dictionary(_), _) => false,
        (Layout::Promise(_, r), Layout::Promise(_, q)) => within(r, q) && each(list, slots(a), slots(j)),
        _ => each(list, slots(a), slots(j)),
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
    pub(crate) open spec fn stores_all(list: Seq<Ty>, x: Seq<Ty>, y: Ty) -> bool { forall |i: int| 0 <= i < x.len() ==> stores(list, #[trigger] x[i], y) }
    pub(crate) open spec fn types(fields: PropertiesId) -> Seq<Ty> { props(fields).map_values(|field: ObjectProp| field.ty) }
    pub(crate) broadcast proof fn queued(list: Seq<Ty>, x: Ty) ensures #![trigger list.push(x)] boxed(list.push(x), x) { assert(list.push(x)[list.len() as int] == x); }
}
}
