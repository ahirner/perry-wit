use vstd::{prelude::*, std_specs::iter::IteratorSpec};
verus! {
#[verifier::prophetic]
pub open spec fn agreement<T, I: Iterator<Item = T>>(
    a: I, z: I, unknown: Option<T>, out: Option<T>) -> bool {
    let s = a.remaining();
    let used = s.len() - z.remaining().len();
    &&& out == if s.len() > 0 && unknown != Some(s[0]) && s.all(|x| x == s[0]) { Some(s[0]) } else { None }
    &&& crate::work() ==> {
        &&& z.remaining() =~= s.skip(used) && z.produces() =~= a.produces().skip(used)
        &&& forall |i: int| 0 <= i < used ==> #[trigger] a.produces()[i] &&
            (i + 1 < used ==> s[i] == s[0] && unknown != Some(s[i]))
        &&& used == s.len() || (used > 0 && (unknown == Some(s[0]) || s[used - 1] != s[0]))
    }
}

pub trait Order: Sized + Structural {
    spec fn le(self, rhs: Self) -> bool;
    proof fn ordered(self, b: Self, c: Self)
        ensures self.le(self), self.le(b) && b.le(self) <==> self == b, self.le(b) && b.le(c) ==> self.le(c);
}

pub trait Ranked: Order {
    spec fn level(self) -> nat;
    proof fn ranked(self, b: Self) requires self.le(b), self != b ensures self.level() < b.level();
}

pub broadcast proof fn reflexive<T: Order>(x: T) ensures #[trigger] x.le(x) { x.ordered(x, x); }
pub broadcast proof fn chain<T: Order>(a: T, b: T, c: T) requires #[trigger] a.le(b), #[trigger] b.le(c) ensures a.le(c) { a.ordered(b, c); }
pub broadcast proof fn ascending<T: Ranked>(a: T, b: T) requires #[trigger] a.le(b), a != b ensures a.level() < b.level() { a.ranked(b); }

impl<T: Order> Order for Option<T> {
    open spec fn le(self, b: Self) -> bool { self.is_some() ==> b.is_some() && self.unwrap().le(b.unwrap()) }
    proof fn ordered(self, b: Self, d: Self) { if let Some(a) = self { a.ordered(b.unwrap_or(a), d.unwrap_or(a)); } }
}

pub open spec fn least<T: Order>(a: T, b: T, j: T) -> bool {
    a.le(j) && b.le(j) && forall |u: T| #![trigger j.le(u)] #![trigger a.le(u), b.le(u)] j.le(u) == (a.le(u) && b.le(u))
}

pub open spec fn advanced<T: Order>(a: T, b: T, j: T, changed: bool) -> bool {
    least(a, b, j) && changed == !b.le(a) && changed == (a != j)
}

pub broadcast proof fn strict<T: Order>(a: T, b: T, j: T)
    requires #[trigger] least(a, b, j),
    ensures advanced(a, b, j, a != j), a.le(b) == (j == b),
{
    a.ordered(j, a); b.ordered(j, b);
    broadcast use chain;
}

pub proof fn join_laws<T: Order>(a: T, b: T, c: T, d: T, same: T, ab: T, ba: T, bc: T, cd: T, l: T, r: T)
    requires least(a, a, same), least(a, b, ab), least(b, a, ba), least(b, c, bc), least(c, d, cd),
        least(ab, c, l), least(a, bc, r),
    ensures same == a, ab == ba, l == r, a.le(c) && b.le(d) ==> ab.le(cd),
        a.le(a), a.le(b) && b.le(a) <==> a == b, a.le(b) && b.le(c) ==> a.le(c),
{
    broadcast use chain;
    a.ordered(b, c); a.ordered(same, a); ab.ordered(ba, ab); l.ordered(r, l);
}
}
