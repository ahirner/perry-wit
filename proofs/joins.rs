use crate::{adapters::{Kind, ObjectProp, PropertiesId, items, outgrown, props}, form::{Content, admits, held, identified, joins, kind_of, within}, records::carries};
verus! {
broadcast use {crate::form::laws::lists, crate::adapters::unique};
pub(crate) use laws::{stores, stores_all, types};
use laws::boxed;
spec fn frame(l: Layout) -> Layout {
    match l {
        Layout::Array(_) | Layout::Tuple(_) | Layout::Sequence(..) => Layout::Array(Ty::NEVER),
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
        Layout::Tuple(list) | Layout::Sequence(list, _) | Layout::Collection { slots: list, .. } => items(list),
        Layout::Record(list) | Layout::Instance { fields: list, .. } => types(list),
        _ => seq![],
    }
}
spec fn each(x: Seq<Ty>, y: Seq<Ty>) -> bool { x.len() == y.len() && forall |i: int| #![trigger x[i]] #![trigger y[i]] 0 <= i < x.len() ==> stores(x[i], y[i]) }
pub(super) closed spec fn of_one_object(a: Layout, b: Layout) -> bool {
    TyKind::Layout(a).sound() && TyKind::Layout(b).sound() && !(a is Function) && frame(a) == frame(b) && (a is Collection ==> slots(a).len() == slots(b).len())
}
pub(super) closed spec fn widens(a: Layout, j: Layout) -> bool {
    frame(a) == frame(j) && match (a, j) {
        (_, Layout::Array(y) | Layout::Dictionary(y)) => stores_all(slots(a), y),
        (Layout::Record(p), Layout::Record(q)) | (Layout::Instance { fields: p, .. }, Layout::Instance { fields: q, .. }) => carries(props(p), props(q)),
        (Layout::Array(_) | Layout::Dictionary(_), _) => false,
        (Layout::Promise(_, r), Layout::Promise(_, q)) => within(r, q) && each(slots(a), slots(j)),
        _ => each(slots(a), slots(j)),
    }
}
pub(crate) mod laws {
    use super::*;
    pub(crate) open spec fn boxed(ty: Ty) -> bool {
        ty == Ty::DYNAMIC || forall |v: Content| #[trigger] admits(ty, v) && identified(v) ==> exists |kept: Ty| #[trigger] outgrown(kept) && kept != Ty::DYNAMIC && admits(kept, v)
    }
    pub(crate) open spec fn stores(x: Ty, y: Ty) -> bool {
        within(x, y) && if y == Ty::DYNAMIC { boxed(x) } else { x == y || kind_of(x).widenable() }
    }
    pub(crate) open spec fn stores_all(x: Seq<Ty>, y: Ty) -> bool { forall |i: int| 0 <= i < x.len() ==> stores(#[trigger] x[i], y) }
    pub(crate) open spec fn types(fields: PropertiesId) -> Seq<Ty> { props(fields).map_values(|field: ObjectProp| field.ty) }
}
}
