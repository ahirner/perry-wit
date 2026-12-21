use crate::bitmap::Bitmap;
use crate::worklist::Reads;
use vstd::prelude::*;

verus! {
#[verifier::opaque]
pub(crate) open spec fn weighted(
    marks: ISet<usize>,
    bound: nat,
    weight: spec_fn(int) -> nat,
) -> nat
    decreases bound,
{
    if bound == 0 {
        0
    } else {
        let i = (bound - 1) as nat;
        weighted(marks, i, weight) + if marks.contains(i as usize) { weight(i as int) } else { 0 }
    }
}

pub(crate) open spec fn unit() -> spec_fn(int) -> nat { |_i: int| 1nat }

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

proof fn weighted_eq(a: ISet<usize>, b: ISet<usize>, bound: nat, weight: spec_fn(int) -> nat)
    requires bound <= usize::MAX,
        forall |j: usize| (j as nat) < bound ==> #[trigger] b.contains(j) == a.contains(j),
    ensures weighted(b, bound, weight) == weighted(a, bound, weight),
    decreases bound,
{
    reveal(weighted);
    if bound > 0 { weighted_eq(a, b, (bound - 1) as nat, weight); }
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
    decreases bound,
{
    reveal(weighted);
    let i = (bound - 1) as nat;
    assert(b.view().contains(i as usize) == (i == index || a.view().contains(i as usize)));
    if i == index { weighted_eq(a.view(), b.view(), i, weight); }
    else { insert_weight(a, b, index, i, weight); }
}
}
