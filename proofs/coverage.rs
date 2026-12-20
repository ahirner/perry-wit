use vstd::prelude::*;

verus! {
// At return, prior restores the selected row to its value before the caller writes it.
#[verifier::prophetic]
pub(crate) open spec fn growing<T, F: Fn() -> T>(
    a: Seq<T>, b: Seq<T>, n: usize, init: F, prior: Option<T>) -> bool {
    &&& a.len() <= b.len() && (b.len() == a.len() || b.len() <= n + 1)
    &&& forall |i: int| 0 <= i < b.len() ==> {
        let v = if i == n { prior.unwrap_or(#[trigger] b[i]) } else { b[i] };
        if i < a.len() { v == a[i] } else { init.ensures((), v) }
    }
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

pub open spec fn add<T>(s: Seq<T>, x: T) -> Seq<T> {
    if s.contains(x) { s } else { s.push(x) }
}

pub(crate) broadcast proof fn prefix_index<T>(s: Seq<T>, n: int, i: int)
    ensures 0 <= i < n <= s.len() ==> (#[trigger] s.take(n))[i] == #[trigger] s[i],
{}

pub broadcast group prefixes {
    Seq::<_>::lemma_take_succ_push,
    Seq::<_>::lemma_push_to_set_commute,
    Seq::<_>::lemma_take_len,
    vstd::seq_lib::lemma_seq_skip_nothing,
}
}
