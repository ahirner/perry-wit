use crate::bitmap::Bitmap;
use crate::worklist::Reads;
use vstd::prelude::*;

verus! {
/// Additive finite sum over `0..len`, shared by bitmap mark potentials and worklist slack.
#[verifier::opaque]
pub(crate) open spec fn sum_nat(len: nat, f: spec_fn(int) -> nat) -> nat
    decreases len,
{
    if len == 0 {
        0
    } else {
        let i = (len - 1) as nat;
        sum_nat(i, f) + f(i as int)
    }
}

proof fn sum_eq(len: nat, a: spec_fn(int) -> nat, b: spec_fn(int) -> nat)
    requires forall |j: int| 0 <= j < len ==> #[trigger] b(j) == a(j),
    ensures sum_nat(len, b) == sum_nat(len, a),
    decreases len,
{
    reveal(sum_nat);
    if len > 0 { sum_eq((len - 1) as nat, a, b); }
}

#[verifier::spinoff_prover]
pub(crate) proof fn sum_point_update(
    len: nat,
    a: spec_fn(int) -> nat,
    b: spec_fn(int) -> nat,
    idx: int,
)
    requires 0 <= idx < len, forall |j: int| 0 <= j < len && j != idx ==> #[trigger] b(j) == a(j),
    ensures sum_nat(len, b) + a(idx) == sum_nat(len, a) + b(idx),
    decreases len,
{
    reveal(sum_nat);
    let i = (len - 1) as int;
    if i == idx { sum_eq(i as nat, a, b); }
    else { sum_point_update(i as nat, a, b, idx); }
}

pub(crate) open spec fn unit() -> spec_fn(int) -> nat { |_i: int| 1nat }

pub(crate) open spec fn weighted(
    marks: ISet<usize>,
    bound: nat,
    weight: spec_fn(int) -> nat,
) -> nat {
    sum_nat(bound, |i: int| if marks.contains(i as usize) { weight(i) } else { 0 })
}

pub(crate) open spec fn space_bounded(a: Bitmap, b: Bitmap, bound: nat) -> bool {
    b.words_len() <= a.words_len() || b.words_len() <= (bound + 63) / 64
}

pub(crate) open spec fn accounted(
    a: Bitmap,
    b: Bitmap,
    bound: nat,
    weight: spec_fn(int) -> nat,
    r0: Reads,
    r1: Reads,
) -> bool {
    r1.positions().len() + weighted(a.view(), bound, weight)
        == r0.positions().len() + weighted(b.view(), bound, weight)
}

#[verifier::spinoff_prover]
pub(crate) proof fn insert_weight(
    a: Bitmap,
    b: Bitmap,
    index: usize,
    bound: nat,
    weight: spec_fn(int) -> nat,
)
    requires (index as nat) < bound, bound <= usize::MAX, !a.has(index),
        b.view() =~= a.view().insert(index),
    ensures weighted(b.view(), bound, weight) == weighted(a.view(), bound, weight) + weight(index as int),
{
    let fa = |i: int| if a.view().contains(i as usize) { weight(i) } else { 0 };
    let fb = |i: int| if b.view().contains(i as usize) { weight(i) } else { 0 };
    assert forall |j: int| 0 <= j < bound && j != index as int implies #[trigger] fb(j) == fa(j) by {
        assert(b.view().contains(j as usize) == a.view().contains(j as usize));
    };
    sum_point_update(bound, fa, fb, index as int);
}
}
