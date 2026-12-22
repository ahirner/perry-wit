use crate::words::OriginWord;
use crate::OriginId;

verus! {
// --- Shared bit-vector lemmas (u8, u32, u64) ---

#[verifier::bit_vector]
pub(crate) broadcast proof fn bit_union(a: u8, b: u8, m: u8)
    ensures #[trigger] ((a | b) & m) != 0 <==> (a & m) != 0 || (b & m) != 0,
{}

mod zero {
    use super::*;
    #[verifier::bit_vector]
    pub(super) broadcast proof fn zero_mask(mask: u64) ensures #[trigger] (0u64 & mask) == 0 {}
}
broadcast use zero::zero_mask;

#[verifier::bit_vector]
proof fn flip_bit(w: u64, b: u32, j: u32)
    requires b < 64, j < 64,
    ensures
        (((w ^ (1u64 << b)) & (1u64 << j)) != 0) == (((w & (1u64 << j)) != 0) != (j == b)),
{}

#[verifier::bit_vector]
proof fn bv_clear_lowest(b: u32, bit: u32, j: u32)
    requires b != 0, bit < 32, (b >> bit) & 1u32 == 1, b << sub(32u32, bit) == 0, j < 32,
    ensures
        (b & (1u32 << bit)) != 0,
        (b & sub(b, 1u32)) < b,
        ((b & sub(b, 1u32)) & (1u32 << j)) != 0 ==> (b & sub(b, 1u32)) != 0,
        (((b & sub(b, 1u32)) & (1u32 << j)) != 0) == ((b & (1u32 << j)) != 0 && j != bit),
{}

// --- OriginWord (u32) bit-extraction semantics ---

pub(crate) open spec fn word_members(w: OriginWord) -> ISet<OriginId> {
    ISet::new(|id: OriginId| w.bits != 0 && id.0 / 32 == w.index.0 && (w.bits & (1u32 << (id.0 % 32))) != 0)
}

pub(crate) open spec fn word_popped(a: OriginWord, b: OriginWord, out: Option<OriginId>) -> bool {
    match out {
        None => a.bits == 0 && b == a && word_members(a) =~= ISet::empty(),
        Some(id) => b.index == a.index && b.bits < a.bits && word_members(a).contains(id)
            && !word_members(b).contains(id) && word_members(a) =~= word_members(b).insert(id),
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_word_pop(a: OriginWord, b: OriginWord, bit: u32)
    requires a.bits != 0, a.index.0 <= u32::MAX / 32, bit == a.bits.trailing_zeros(),
        b.index == a.index, b.bits == (a.bits & sub(a.bits, 1u32)),
    ensures bit < 32, a.index.0 * 32 + bit <= u32::MAX,
        word_popped(a, b, Some(OriginId((a.index.0 * 32 + bit) as u32))),
{
    vstd::std_specs::bits::axiom_u32_trailing_zeros(a.bits);
    let popped = OriginId((a.index.0 * 32 + bit) as u32); bv_clear_lowest(a.bits, bit, bit);
    assert(popped.0 / 32 == a.index.0 && popped.0 % 32 == bit);
    assert forall |id: OriginId| #[trigger] word_members(a).contains(id) <==> word_members(b).insert(popped).contains(id) by {
        if id.0 / 32 == a.index.0 { bv_clear_lowest(a.bits, bit, id.0 % 32); assert((id.0 % 32 == bit) == (id == popped)); }
    }
}

// --- Bitmap (Vec<u64>) abstract set & word-space model ---

impl Bitmap {
    pub(crate) closed spec fn words_len(self) -> nat { self.words@.len() }

    pub(crate) closed spec fn view(self) -> ISet<usize> {
        ISet::new(|i: usize| {
            let w = i / 64;
            w < self.words@.len() && (self.words@[w as int] & (1u64 << ((i % 64) as u32))) != 0
        })
    }

    pub(crate) open spec fn has(self, index: usize) -> bool { self.view().contains(index) }

    pub(crate) open spec fn updated(self, after: Self, i: usize, present: bool, changed: bool) -> bool {
        &&& changed == (self.has(i) != present)
        &&& !changed ==> after == self
        &&& after.view() =~= if present { self.view().insert(i) } else { self.view().remove(i) }
        &&& crate::space() ==> after.words_len() <= if present && i / 64 >= self.words_len() { (i / 64 + 1) as nat } else { self.words_len() }
        &&& (present || crate::work()) ==> self.words_len() <= after.words_len()
    }
}

proof fn flip(a: Bitmap, b: Bitmap, i: usize, present: bool, prior: u64)
    requires
        a.has(i) != present,
        a.words@.len() <= b.words@.len(),
        i / 64 < b.words@.len(),
        prior == if i / 64 < a.words@.len() { a.words@[(i / 64) as int] } else { 0u64 },
        b.words@[(i / 64) as int] == (prior ^ (1u64 << ((i % 64) as u32))),
        forall |k: int| 0 <= k < b.words@.len() && k != (i / 64) as int ==>
            #[trigger] b.words@[k] == if k < a.words@.len() { a.words@[k] } else { 0u64 },
    ensures b.view() =~= if present { a.view().insert(i) } else { a.view().remove(i) },
{
    let bit = (i % 64) as u32;
    assert forall |j: usize| #[trigger] b.view().contains(j) <==>
        (if i == j { present } else { a.view().contains(j) }) by {
        let p = (j % 64) as u32;
        flip_bit(prior, bit, p);
        if i / 64 == j / 64 {
            assert((p == bit) == (i == j));
        }
    }
}
}
