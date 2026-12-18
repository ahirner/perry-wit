use vstd::prelude::*;

verus! {
pub(crate) broadcast proof fn prepend<T>(t: T, b: Seq<T>)
    ensures (#[trigger] (seq![t] + b)).to_set() =~= b.to_set().insert(t),
{
    vstd::seq_lib::seq_to_set_distributes_over_add(seq![t], b);
    Seq::empty().lemma_push_to_set_commute(t);
}

pub(crate) broadcast proof fn tail<T>(a: Seq<T>)
    requires a.len() > 0,
    ensures
        a =~= seq![a[0]] + #[trigger] a.skip(1),
        a.to_set() == a.skip(1).to_set().insert(a[0]),
        a.no_duplicates() ==> a.skip(1).no_duplicates() && !a.skip(1).contains(a[0])
            && a.skip(1).to_set() =~= a.to_set().remove(a[0]),
{
    vstd::seq_lib::lemma_seq_skip_contains(a, 1, a[0]);
    prepend(a[0], a.skip(1));
}

#[verifier::prophetic]
pub(crate) open spec fn growing<T, F: Fn() -> T>(a: Seq<T>, b: Seq<T>, n: usize, init: F) -> bool {
    &&& a.len() <= b.len() && (b.len() == a.len() || b.len() <= n + 1)
    &&& forall |i: int| 0 <= i < b.len() ==>
        if i < a.len() { #[trigger] b[i] == a[i] } else { init.ensures((), b[i]) }
}

// Only the selected row may be overwritten. Any gap receives the same initializer.
#[verifier::prophetic]
pub(crate) open spec fn materialized<T, F: Fn() -> T>(
    a: Seq<T>, b: Seq<T>, n: usize, init: F, prior: T, after: T) -> bool {
    &&& b.len() == if n < a.len() { a.len() } else { (n + 1) as nat }
    &&& if n < a.len() { prior == a[n as int] } else { init.ensures((), prior) }
    &&& b[n as int] == after
    &&& forall |i: int| 0 <= i < b.len() && i != n ==>
        if i < a.len() { #[trigger] b[i] == a[i] } else { init.ensures((), b[i]) }
}

// Full coverage at the independently derived cardinality is a bijection.
pub(crate) proof fn bijection<T>(required: Set<T>, trace: Seq<T>)
    requires required.len() == trace.len(), required.subset_of(trace.to_set()),
    ensures trace.no_duplicates(), trace.to_set() == required,
{
    let seen = trace.to_set();
    trace.lemma_cardinality_of_set();
    vstd::set_lib::lemma_len_subset(required, seen);
    trace.lemma_no_dup_set_cardinality();
    vstd::set_lib::lemma_subset_equality(required, seen);
}

pub(crate) broadcast proof fn present<T>(a: Seq<T>, i: int)
    requires 0 <= i < a.len(),
    ensures a.to_set().contains(#[trigger] a[i]), a.to_set().insert(a[i]) == a.to_set(),
{ assert(a.to_set().insert(a[i]) =~= a.to_set()); }

pub open spec fn add<T>(s: Seq<T>, x: T) -> Seq<T> {
    if s.contains(x) { s } else { s.push(x) }
}

// Retain the first position of every observable result, even if several
// premises have the same image. A projection may hide a premise entirely.
pub open spec fn accumulate<S, T>(order: Seq<T>, input: Seq<S>, observe: spec_fn(S) -> Option<T>) -> Seq<T>
    decreases input.len(),
{
    if input.len() == 0 { order } else {
        let prev = accumulate(order, input.drop_last(), observe);
        match observe(input.last()) { Some(v) => add(prev, v), None => prev }
    }
}

pub broadcast proof fn prefix<T>(v: Seq<T>, i: int)
    requires 0 <= i < v.len(),
    ensures
        #![trigger v.take(i), v[i]]
        v.take(i + 1).drop_last() == v.take(i), v.take(i + 1).last() == v[i],
        v.take(i + 1) == v.take(i).push(v[i]), v.take(i + 1).to_set() == v.take(i).to_set().insert(v[i]),
{
    assert(v.take(i + 1) =~= v.take(i).push(v[i]));
    inserted(v.take(i), v[i], v.take(i + 1));
}

pub broadcast group prefixes {
    prefix,
    Seq::<_>::lemma_take_len,
    vstd::seq_lib::lemma_seq_skip_nothing,
}

pub proof fn concatenate<S, T>(s: Seq<T>, a: Seq<S>, b: Seq<S>, f: spec_fn(S) -> Option<T>)
    ensures accumulate(s, a + b, f) == accumulate(accumulate(s, a, f), b, f),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a + b).drop_last() =~= a + b.drop_last());
        concatenate(s, a, b.drop_last(), f);
    } else { assert(a + b == a); }
}

pub proof fn last_witness<S>(s: Seq<S>, p: spec_fn(S) -> bool)
    requires s.len() > 0,
    ensures (exists |x: S| #[trigger] s.to_set().contains(x) && p(x)) <==>
        p(s.last()) || (exists |x: S| #[trigger] s.drop_last().to_set().contains(x) && p(x)),
{
    let b = s.drop_last();
    assert(b.push(s.last()) =~= s);
    inserted(b, s.last(), s);
    assert(s.to_set().contains(s.last()));
}

pub proof fn accumulated<S, T>(start: Seq<T>, s: Seq<S>, f: spec_fn(S) -> Option<T>)
    ensures
        forall |w: T| #[trigger] accumulate(start, s, f).to_set().contains(w) <==>
            start.to_set().contains(w) || (exists |k: S| #[trigger] s.to_set().contains(k) && f(k) == Some(w)),
        start.no_duplicates() ==> accumulate(start, s, f).no_duplicates(),
        accumulate(start, s, f).len() <= start.len() + s.len(),
    decreases s.len(),
{
    if s.len() == 0 { assert(s.to_set() =~= Set::empty()); return; }
    let p = s.drop_last();
    let k = s.last();
    let r = accumulate(start, p, f);
    accumulated(start, p, f);
    if let Some(x) = f(k) { inserted(r, x, add(r, x)); }
    assert forall |w: T| #[trigger] accumulate(start, s, f).to_set().contains(w) <==>
        start.to_set().contains(w) || (exists |a: S| #[trigger] s.to_set().contains(a) && f(a) == Some(w)) by {
        last_witness(s, |x: S| f(x) == Some(w));
    }
}

pub(crate) proof fn inserted<T>(s: Seq<T>, v: T, r: Seq<T>)
    requires r == s.push(v) || (s.contains(v) && r == s),
    ensures r.contains(v), r.to_set() == s.to_set().insert(v), s.to_set().subset_of(r.to_set()),
        s.no_duplicates() && !s.contains(v) ==> r.no_duplicates(),
{
    if s.contains(v) && r == s { assert(r.to_set() =~= s.to_set().insert(v)); }
    else {
        assert(r[s.len() as int] == v);
        s.lemma_push_to_set_commute(v);
    }
}
}
