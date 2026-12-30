verus! {
broadcast use Seq::<_>::lemma_take_len;
spec fn word(kind: TyKind) -> bool { kind.scalar() is Some || (kind matches TyKind::Integer(domain) && domain.bits() <= 32) }
spec fn share(t: &TypeTable, members: Seq<Ty>, storage: Option<Storage>, scalar: bool) -> bool {
    forall |i: int| 0 <= i < members.len() ==> (t.look(#[trigger] members[i]).storage(members[i]) matches Some(s) ==> storage == Some(s)) && (word(t.look(members[i])) ==> scalar)
}
spec fn object(kind: TyKind) -> bool { kind is Layout || kind is Native || kind is Regex || kind is Timer }
/// The kinds hold no two objects with different representations.
spec fn alike(t: &TypeTable, a: Ty, b: Ty) -> bool {
    match (t.look(a), t.look(b)) {
        (TyKind::Layout(x), TyKind::Layout(y)) => match (x, y) {
            (Layout::Array(_), Layout::Array(_)) | (Layout::Record(_), Layout::Record(_)) | (Layout::Promise(..), Layout::Promise(..)) | (Layout::Function(_), Layout::Function(_)) => true,
            (Layout::Dictionary(x), Layout::Dictionary(y)) => (x == Ty::DYNAMIC) == (y == Ty::DYNAMIC),
            (Layout::Collection { class: c, .. }, Layout::Collection { class: d, .. }) => c == d && (c is Iterator ==> a == b),
            _ => a == b,
        },
        (x, y) => object(x) && object(y) ==> x == y || x is Regex && y is Regex,
    }
}
/// Without a box, one representation holds every member. Beside a word, it is that of a record or of bytes.
pub(super) closed spec fn native(t: &TypeTable, s: Seq<Ty>, out: UnionFamily) -> bool {
    out is Boxed || (forall |i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() ==> alike(t, #[trigger] s[i], #[trigger] s[j]))
        && forall |i: int| 0 <= i < s.len() ==> match t.look(#[trigger] s[i]) {
            TyKind::Layout(Layout::Record(_)) | TyKind::Native(BuiltinHome::Uint8ArrayPrototype) => true,
            kind => (object(kind) ==> out is Aggregate) && (word(kind) ==> out is Scalar),
        }
}
}
