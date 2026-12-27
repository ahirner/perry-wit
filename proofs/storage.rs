use crate::adapters::form;
verus! {
/// Two objects have one representation. Functions, promises and class instances have their own rules.
pub(super) open spec fn alike(t: &TypeTable, a: Ty, b: Ty) -> bool {
    match (t.look(a), t.look(b)) {
        (TyKind::Layout(x), TyKind::Layout(y)) => match (x, y) {
            (Layout::Function(_) | Layout::Promise(..) | Layout::Instance { .. }, _) | (_, Layout::Function(_) | Layout::Promise(..) | Layout::Instance { .. }) => true,
            (Layout::Array(_), Layout::Array(_)) => true,
            (Layout::Tuple(_), Layout::Tuple(_)) => a == b,
            (Layout::Record(_), Layout::Record(_)) => true,
            (Layout::Dictionary(x), Layout::Dictionary(y)) => (x == Ty::DYNAMIC) == (y == Ty::DYNAMIC),
            (Layout::Collection { class: c, .. }, Layout::Collection { class: d, .. }) => c == d,
            _ => false,
        },
        (TyKind::Layout(x), other) | (other, TyKind::Layout(x)) => x is Function || x is Promise || x is Instance || !opaque(other),
        (x, y) => opaque(x) && opaque(y) ==> x == y || x is Regex && y is Regex,
    }
}
/// An object whose representation the runtime owns.
pub(super) open spec fn opaque(kind: TyKind) -> bool { kind is Native || kind is Regex || kind is Timer }
/// The objects of a union that is not boxed have one representation. Beside a scalar, it is that of a record or of bytes.
pub(super) open spec fn native(t: &TypeTable, members: Seq<Ty>, out: UnionFamily) -> bool {
    out is Boxed || {
        &&& forall |i: int, j: int| 0 <= i < members.len() && 0 <= j < members.len() ==> alike(t, #[trigger] members[i], #[trigger] members[j])
        &&& forall |i: int| 0 <= i < members.len() && t.look(#[trigger] members[i]).scalar() is Some ==> out is Scalar
        &&& out is Scalar ==> forall |i: int| 0 <= i < members.len() ==> match t.look(#[trigger] members[i]) {
            TyKind::Layout(Layout::Array(_) | Layout::Tuple(_) | Layout::Collection { .. } | Layout::Dictionary(_)) => false,
            other => opaque(other) ==> other == TyKind::Native(BuiltinHome::Uint8ArrayPrototype),
        }
    }
}
/// The first `n` members have the storage, if they are objects, and `scalar` tells of any scalar.
pub(super) open spec fn stored(t: &TypeTable, members: Seq<Ty>, n: int, storage: Option<Storage>, scalar: bool) -> bool {
    forall |i: int| 0 <= i < n ==> {
        &&& t.look(#[trigger] members[i]).storage(members[i]) matches Some(s) ==> storage == Some(s)
        &&& t.look(members[i]).scalar() is Some ==> scalar
    }
}
}
