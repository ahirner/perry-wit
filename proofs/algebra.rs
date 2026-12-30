use crate::form::{Content, admits, alternatives, carries, every, identified, integral, joins, kind_of, refers, nullish};
use crate::{adapters::unique, law::{Order, least}};
verus! {
broadcast use { crate::form::laws::lists, unique };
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
}
