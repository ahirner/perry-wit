use vstd::prelude::*;
verus! {
pub broadcast proof fn pushed<T>(s: Seq<T>, v: T)
    ensures (#[trigger] s.push(v)).contains(v),
{ broadcast use vstd::seq_lib::lemma_seq_contains_after_push; }
pub broadcast proof fn push_keeps<T>(s: Seq<T>, a: T, x: T)
    ensures #![trigger s.push(a), s.contains(x)] s.contains(x) ==> s.push(a).contains(x),
{ broadcast use vstd::seq_lib::lemma_seq_contains_after_push; }

pub broadcast proof fn popped<T>(s: Seq<T>)
    requires s.len() > 0,
    ensures (#[trigger] s.subrange(0, s.len() - 1)).push(s.last()) == s, s.contains(s.last()),
{ assert(s.subrange(0, s.len() - 1).push(s.last()) =~= s); }

pub broadcast proof fn tail_contains<T>(s: Seq<T>, x: T)
    requires s.len() > 0, s.no_duplicates(),
    ensures #[trigger] s.subrange(1, s.len() as int).contains(x) <==> s.contains(x) && x != s[0],
{
    let t = s.subrange(1, s.len() as int);
    if s.contains(x) && x != s[0] { assert(t[s.index_of(x) - 1] == x); }
}

pub broadcast proof fn inserts<T>(s: Seq<T>, i: int, x: T)
    requires 0 <= i <= s.len(),
    ensures (#[trigger] s.insert(i, x)).to_set() =~= s.to_set().insert(x),
{
    let t = s.insert(i, x);
    assert(t[i] == x);
    assert forall |y: T| s.contains(y) implies t.contains(y) by {
        let j = s.index_of(y);
        assert(t[if j < i { j } else { j + 1 }] == y);
    }
}

pub type Cases<T> = spec_fn(T) -> bool;
pub open spec fn covers<T>(fact: Cases<T>, cases: Cases<T>) -> bool { forall |x: T| #[trigger] cases(x) ==> fact(x) }

pub open spec fn between(a: int, x: int, b: int) -> bool { a <= x <= b || b <= x <= a }
pub trait Order: Sized + Structural {
    spec fn le(self, rhs: Self) -> bool;
    proof fn ordered(self, b: Self, c: Self)
        ensures self.le(self), self.le(b) && b.le(self) ==> self == b, self.le(b) && b.le(c) ==> self.le(c);
}
pub open spec fn least<T: Order>(a: T, b: T, j: T) -> bool {
    a.le(j) && b.le(j) && forall |u: T| a.le(u) && b.le(u) ==> #[trigger] j.le(u)
}
pub broadcast group order { dominated, reflexive }
pub broadcast proof fn dominated<T: Order>(a: T, b: T, j: T)
    requires #[trigger] least(a, b, j),
    ensures a.le(b) <==> j == b,
{ b.ordered(a, j); j.ordered(b, a); }
pub broadcast proof fn reflexive<T: Order>(x: T) ensures #[trigger] x.le(x) { x.ordered(x, x); }
}
