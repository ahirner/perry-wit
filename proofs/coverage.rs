use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
#[verifier::prophetic]
pub(crate) open spec fn finite<I: Iterator>(it: I) -> bool {
    it.obeys_prophetic_iter_laws() && it.decrease().is_some()
}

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
