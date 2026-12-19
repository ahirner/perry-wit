use vstd::prelude::*;
verus! {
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
    &&& forall |u: T| #[trigger] a.le(u) && b.le(u) ==> j.le(u)
}

pub open spec fn upper<T: Order>(d: T, given: Set<T>) -> bool {
    forall |x: T| #[trigger] given.contains(x) ==> x.le(d)
}

pub open spec fn summary<T: Order>(d: T, given: Set<T>) -> bool {
    upper(d, given) && forall |u: T| #[trigger] upper(u, given) ==> d.le(u)
}

pub proof fn extend<T: Order>(a: T, given: Set<T>, incoming: T, b: T)
    requires summary(a, given), least(a, incoming, b),
    ensures summary(b, given.insert(incoming)),
{
    let next = given.insert(incoming);
    assert forall |x: T| #[trigger] next.contains(x) implies x.le(b) by {
        if given.contains(x) { x.ordered(a, b); }
    }
    assert forall |u: T| #[trigger] upper(u, next) implies b.le(u) by {
        assert forall |x: T| #[trigger] given.contains(x) implies x.le(u) by {
            assert(next.contains(x));
        }
        assert(next.contains(incoming));
        assert(upper(u, given));
    }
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
    assert forall |s: Set<T>| #[trigger] summary(a, s) implies summary(j, s.insert(b)) && (s.contains(b) ==>
        a == j) by {
        extend(a, s, b, j);
    }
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
