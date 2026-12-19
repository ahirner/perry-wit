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

pub broadcast group prefixes {
    Seq::<_>::lemma_take_succ_push,
    Seq::<_>::lemma_push_to_set_commute,
    Seq::<_>::lemma_take_len,
    vstd::seq_lib::lemma_seq_skip_nothing,
}
}
