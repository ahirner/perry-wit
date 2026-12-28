use vstd::prelude::*;
verus! {
pub broadcast proof fn inserts<T>(s: Seq<T>, i: int, x: T)
    requires 0 <= i <= s.len(),
    ensures (#[trigger] s.insert(i, x)).to_set() =~= s.to_set().insert(x),
{
    broadcast use Seq::<_>::to_set_ensures;
    let t = s.insert(i, x);
    assert(t[i] == x);
    assert forall |r: T| s.contains(r) implies t.contains(r) by {
        let j = s.index_of(r);
        assert(t[if j < i { j } else { j + 1 }] == r);
    }
}

pub broadcast proof fn tail_contains<T>(s: Seq<T>, x: T)
    requires s.len() > 0,
    ensures
        s.contains(x) <==> #[trigger] s.subrange(1, s.len() as int).contains(x) || x==s[0],
        s.no_duplicates() ==> (s.subrange(1, s.len() as int).contains(x) <==> s.contains(x) && x!=s[0]),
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

pub broadcast proof fn word_quotient(n: int, d: int)
    requires d == 8 || d == 16,
    ensures #[trigger] (n / d) == if d == 16 { n / 16 } else { n / 8 },
{}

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

/// Every upper bound contains the seeds and all images, and these suffice.
pub open spec fn generated<B>(seed:ISet<B>,out:ISet<B>,closed:spec_fn(ISet<B>)->bool)->bool {
    forall |z:ISet<B>| #![trigger out.subset_of(z)] #![trigger seed.subset_of(z)] out.subset_of(z) <==> (seed<=z && closed(z))
}

pub open spec fn image<A,B>(src:ISet<A>,rel:spec_fn(A,B)->bool,out:ISet<B>)->bool {
    generated(ISet::empty(),out,|z:ISet<B>|
        forall |x:A,y:B| src.contains(x) && #[trigger] rel(x,y) ==> z.contains(y))
}

pub trait Order: Sized + Structural {
    spec fn le(self, rhs: Self) -> bool;
    proof fn ordered(self, b: Self, c: Self)
        ensures self.le(self), self.le(b) && b.le(self) ==> self == b, self.le(b) && b.le(c) ==> self.le(c);
}
pub open spec fn least<T: Order>(a: T, b: T, j: T) -> bool {
    a.le(j) && b.le(j) && forall |u: T| a.le(u) && b.le(u) ==> #[trigger] j.le(u)
}
pub open spec fn sup<A,T:Order>(s:Seq<A>, f:spec_fn(A)->T, x:T) -> bool {
    forall |u:T| #[trigger] x.le(u) <==> (forall |a:A| #[trigger] s.contains(a) ==> f(a).le(u))
}
pub proof fn fold<A,T:Order>(s:Seq<A>,f:spec_fn(A)->T,a:A,x:T,y:T)
    requires sup(s,f,x), least(x,f(a),y),
    ensures sup(s.push(a),f,y)
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    let t=s.push(a);
    assert forall |u:T| #[trigger] y.le(u) <==> (forall |b:A| #[trigger] t.contains(b) ==> f(b).le(u)) by {
        x.ordered(y,u);
        f(a).ordered(y,u);
        assert(t.contains(a));
        assert forall |b:A| #[trigger] s.contains(b) implies t.contains(b) by {}
    }
}
pub broadcast proof fn dominated<T: Order>(a: T, b: T, j: T)
    requires #[trigger] least(a, b, j),
    ensures a.le(b) <==> j == b, b.le(a) <==> j == a,
{
    a.ordered(b, j); b.ordered(a, j); j.ordered(a, b); j.ordered(b, a);
}
pub broadcast proof fn reflexive<T: Order>(x: T) ensures #[trigger] x.le(x) { x.ordered(x, x); }
}
