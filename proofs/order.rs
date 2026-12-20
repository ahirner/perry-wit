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

#[verifier::bit_vector]
pub(crate) broadcast proof fn bit_union(a: u8, b: u8, mask: u8)
    ensures #[trigger] ((a | b) & mask) != 0 <==> (a & mask) != 0 || (b & mask) != 0,
{}

pub trait Order: Sized + Structural {
    spec fn le(self, rhs: Self) -> bool;
    spec fn level(self) -> nat;

    proof fn ordered(self, b: Self, c: Self)
        ensures self.le(self),
            self.le(b) && b.le(self) <==> self == b,
            self.le(b) && b.le(c) ==> self.le(c),
            self.le(b) && self != b ==> self.level() < b.level();
}

pub broadcast proof fn reflexive<T: Order>(x: T)
    ensures #[trigger] x.le(x),
{
    x.ordered(x, x);
}

pub broadcast proof fn chain<T: Order>(a: T, b: T, c: T)
    requires #[trigger] a.le(b), #[trigger] b.le(c),
    ensures a.le(c), a != b ==> a.level() < b.level(),
{ a.ordered(b, c); }

impl<T: Order> Order for Option<T> {
    open spec fn le(self, b: Self) -> bool {
        self.is_some() ==> b.is_some() && self.unwrap().le(b.unwrap())
    }
    open spec fn level(self) -> nat { if let Some(t) = self { 1 + t.level() } else { 0 } }
    proof fn ordered(self, b: Self, d: Self) {
        if let Some(a) = self { a.ordered(b.unwrap_or(a), d.unwrap_or(a)); }
    }
}

pub open spec fn least<T: Order>(a: T, b: T, j: T) -> bool {
    &&& a.le(j) && b.le(j)
    &&& forall |u: T| #![trigger j.le(u)] #![trigger a.le(u)] j.le(u) == (a.le(u) && b.le(u))
}

pub open spec fn summary<T: Order>(d: T, given: Set<T>) -> bool {
    forall |u: T| #[trigger] d.le(u) == (forall |x: T| #![trigger given.contains(x)] #![trigger x.le(u)] given.contains(x) ==> x.le(u))
}

pub open spec fn advanced<T: Order>(a: T, b: T, j: T, changed: bool) -> bool {
    &&& least(a, b, j)
    &&& changed == !b.le(a) && changed == (a != j)
    &&& changed ==> a.level() < j.level()
    &&& forall |s: Set<T>| #[trigger] summary(a, s) ==> summary(j, s.insert(b)) && (s.contains(b) ==> !changed)
}

pub broadcast proof fn strict<T: Order>(a: T, b: T, j: T)
    requires #[trigger] least(a, b, j),
    ensures advanced(a, b, j, a != j), a.le(b) == (j == b),
{
    a.ordered(j, a);
    b.ordered(j, b);
    broadcast use chain;
}

pub proof fn join_laws<T: Order>(a: T, b: T, c: T, d: T, same: T, ab: T, ba: T, bc: T, cd: T, l: T, r: T)
    requires least(a, a, same), least(a, b, ab), least(b, a, ba), least(b, c, bc), least(c, d, cd),
        least(ab, c, l), least(a, bc, r),
    ensures same == a, ab == ba, l == r, a.le(c) && b.le(d) ==> ab.le(cd),
        a.le(a), a.le(b) && b.le(a) <==> a == b,
        a.le(b) && b.le(c) ==> a.le(c),
{
    broadcast use chain;
    a.ordered(same, a);
}
}
