use crate::adapters::form;
verus! {
/// Two objects have one representation.
pub(super) open spec fn alike(t: &TypeTable, a: Ty, b: Ty) -> bool {
    match (t.look(a), t.look(b)) {
        (TyKind::Layout(x), TyKind::Layout(y)) => match (x, y) {
            (Layout::Array(_), Layout::Array(_)) | (Layout::Record(_), Layout::Record(_)) => true,
            (Layout::Promise(..), Layout::Promise(..)) | (Layout::Function(_), Layout::Function(_)) => true,
            (Layout::Tuple(_), Layout::Tuple(_)) | (Layout::Instance { .. }, Layout::Instance { .. }) => a == b,
            (Layout::Dictionary(x), Layout::Dictionary(y)) => (x == Ty::DYNAMIC) == (y == Ty::DYNAMIC),
            (Layout::Collection { class: c, .. }, Layout::Collection { class: d, .. }) => c == d && (c is Iterator ==> a == b),
            _ => false,
        },
        (TyKind::Layout(_), other) | (other, TyKind::Layout(_)) => !opaque(other),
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
            TyKind::Layout(layout) => layout is Record,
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
