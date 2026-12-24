use vstd::prelude::*;
verus! {
pub broadcast proof fn pop_push<T>(s: Seq<T>)
    requires s.len() > 0,
    ensures (#[trigger] s.subrange(0, s.len() - 1)).push(s.last()) =~= s,
{}

pub broadcast proof fn tail_contains<T>(s: Seq<T>, x: T)
    requires s.len() > 0, s.no_duplicates(),
    ensures #[trigger] s.subrange(1, s.len() as int).contains(x) <==> s.contains(x) && x != s[0],
{
    let t = s.subrange(1, s.len() as int);
    if s.contains(x) && x != s[0] { assert(t[s.index_of(x) - 1] == x); }
    if t.contains(x) { assert(s[t.index_of(x) + 1] == x); }
}

pub broadcast proof fn any_here<T>(s: Seq<T>, i: int, p: spec_fn(T) -> bool)
    requires 0 <= i < s.len(),
    ensures (#[trigger] s.take(i).any(p)) || p(s[i]) ==> s.any(p),
{
    if s.take(i).any(p) { let j = choose |j: int| 0 <= j < i && #[trigger] p(s.take(i)[j]); assert(p(s[j])); }
}

pub open spec fn projected<T>(stored: Set<T>, p: spec_fn(T) -> T) -> bool { forall |x: T| #[trigger] stored.contains(x) ==> p(x) == x }
pub open spec fn disjoint_classes<T>(s: Set<T>, t: Set<T>, p: spec_fn(T) -> T) -> bool {
    forall |a: T, b: T| #[trigger] s.contains(a) && #[trigger] t.contains(b) && p(a) == p(b) ==> a == b
}
pub broadcast proof fn stored_once<T>(s: Set<T>, t: Set<T>, p: spec_fn(T) -> T)
    requires projected(s, p), projected(t, p),
    ensures #[trigger] disjoint_classes(s, t, p),
{}

pub open spec fn total<T>(s: Seq<T>, f: spec_fn(T) -> nat) -> nat decreases s.len() {
    if s.len() == 0 { 0 } else { total(s.drop_last(), f) + f(s.last()) }
}
pub broadcast proof fn total_update<T>(s: Seq<T>, i: int, x: T, f: spec_fn(T) -> nat)
    requires 0 <= i < s.len(),
    ensures #[trigger] total(s.update(i, x), f) + f(s[i]) == total(s, f) + f(x),
    decreases s.len(),
{
    let z = s.update(i, x);
    if i == s.len() - 1 { assert(z.drop_last() =~= s.drop_last()); }
    else { assert(z.drop_last() =~= s.drop_last().update(i, x)); total_update(s.drop_last(), i, x, f); }
}

/// Equal keys select interchangeable requests.
pub open spec fn faithful<T, K>(key: spec_fn(T) -> K, same: spec_fn(T, T) -> bool) -> bool {
    forall |a: T, b: T| #[trigger] key(a) == #[trigger] key(b) ==> same(a, b)
}

pub type Cases<T> = spec_fn(T) -> bool;
pub open spec fn covers<T>(fact: Cases<T>, cases: Cases<T>) -> bool { forall |x: T| #[trigger] cases(x) ==> fact(x) }
pub open spec fn raises<T>(cases: Cases<T>, question: Cases<T>) -> bool { exists |x: T| #[trigger] cases(x) && question(x) }
pub open spec fn warranted<T>(fact: Cases<T>, cases: Cases<T>, question: Cases<T>) -> bool { raises(fact, question) ==> raises(cases, question) }

pub open spec fn between(a: int, x: int, b: int) -> bool { a <= x <= b || b <= x <= a }
pub open spec fn monotone_in_each_argument(f: spec_fn(int, int) -> int) -> bool {
    &&& forall |a: int, x: int, b: int, y: int| between(a, x, b) ==> #[trigger] between(f(a, y), f(x, y), f(b, y))
    &&& forall |x: int, a: int, y: int, b: int| between(a, y, b) ==> #[trigger] between(f(x, a), f(x, y), f(x, b))
}
pub proof fn corners_bound_box(f: spec_fn(int, int) -> int, a: (int, int), b: (int, int), x: int, y: int)
    requires monotone_in_each_argument(f), a.0 <= x <= a.1, b.0 <= y <= b.1,
    ensures
        f(a.0, b.0) <= f(x, y) || f(a.0, b.1) <= f(x, y) || f(a.1, b.0) <= f(x, y) || f(a.1, b.1) <= f(x, y),
        f(x, y) <= f(a.0, b.0) || f(x, y) <= f(a.0, b.1) || f(x, y) <= f(a.1, b.0) || f(x, y) <= f(a.1, b.1),
{
    assert(between(f(a.0, y), f(x, y), f(a.1, y)));
    assert(between(f(a.0, b.0), f(a.0, y), f(a.0, b.1)));
    assert(between(f(a.1, b.0), f(a.1, y), f(a.1, b.1)));
}

pub open spec fn reached<S>(start: Cases<S>, step: spec_fn(S, S) -> bool, steps: nat) -> Cases<S> decreases steps {
    |s: S| if steps == 0 { start(s) } else { exists |p: S| #[trigger] reached(start, step, (steps - 1) as nat)(p) && step(p, s) }
}
pub proof fn closed_fact_covers_reachable<S>(fact: Cases<S>, start: Cases<S>, step: spec_fn(S, S) -> bool, steps: nat)
    requires covers(fact, start), forall |p: S, s: S| fact(p) && #[trigger] step(p, s) ==> fact(s),
    ensures covers(fact, reached(start, step, steps)),
    decreases steps,
{
    if steps > 0 { closed_fact_covers_reachable(fact, start, step, (steps - 1) as nat); }
}

pub trait Order: Sized + Structural {
    spec fn le(self, rhs: Self) -> bool;
    proof fn ordered(self, b: Self, c: Self)
        ensures self.le(self), self.le(b) && b.le(self) ==> self == b, self.le(b) && b.le(c) ==> self.le(c);
}
pub open spec fn least<T: Order>(a: T, b: T, j: T) -> bool {
    a.le(j) && b.le(j) && forall |u: T| a.le(u) && b.le(u) ==> #[trigger] j.le(u)
}
pub broadcast proof fn dominated<T: Order>(a: T, b: T, j: T)
    requires #[trigger] least(a, b, j),
    ensures a.le(b) <==> j == b, b.le(a) <==> j == a,
{
    a.ordered(b, j); b.ordered(a, j); j.ordered(a, b); j.ordered(b, a);
}
pub broadcast proof fn reflexive<T: Order>(x: T) ensures #[trigger] x.le(x) { x.ordered(x, x); }
}
