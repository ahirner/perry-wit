use crate::form::{Content, admits, alternatives, carries, every, fits, identified, integral, joins, kind_of, refers, nullish};
use crate::{adapters::unique, law::{Order, least}};
verus! {
broadcast use { crate::form::laws::lists, unique };
pub(crate) open spec fn named(t: TypeTable, ty: Ty) -> Option<Ty> {
    let source = match kind_of(t.now(ty)) { TyKind::Caught(payload) => payload, _ => ty };
    if every(t.now(source), |k: TyKind| !k.unnamed()) { Some(source) } else { None }
}
impl Order for Ty {
    open(crate) spec fn le(self, b: Self) -> bool {
        use TyKind::*;
        self == b || match (kind_of(self), kind_of(b)) {
            (Bottom, _) => true, (_, Bottom) => false,
            (Never, _) | (Literal(_) | String, String) | (BooleanLiteral(_) | Boolean, Boolean) | (NumberLiteral(_) | Int32 | Number, Number) => true,
            (x, y) => y is Int32 && integral(x),
        }
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
/// Two texts have a least common type, but a union holds them without admitting others.
pub(super) open spec fn decides(a: Ty, b: Ty, out: Option<Ty>) -> bool {
    let texts = a != b && kind_of(a) is Literal && kind_of(b) is Literal;
    match out { Some(j) => !texts && least(a, b, j), None => texts || forall |u: Ty| #[trigger] a.le(u) ==> !b.le(u) }
}
/// An object converts itself, so that it can become any primitive.
pub(super) open spec fn converts(v: Content, p: Content) -> bool { if identified(v) { !identified(p) } else { p == v } }
pub(super) open spec fn yields(adds: bool, a: Content, b: Content, out: Content) -> bool {
    exists |p: Content, q: Content| #[trigger] converts(a, p) && #[trigger] converts(b, q) && !(p is Symbol || q is Symbol)
        && if adds && (p is String || q is String) { out is String } else { (p is BigInt) == (q is BigInt) && if p is BigInt { out is BigInt } else { out is Number } }
}
pub(super) open spec fn counts(class: ValueClass, adds: bool, p: Content) -> bool { match p { Content::Symbol(_) => false, Content::BigInt(_) => class is BigInt, Content::String(_) if adds => class is String, _ => class is Number } }
}
