use crate::words::OriginWord;
use crate::OriginId;

verus! {
// --- Shared bit-vector lemmas (u8, u32, u64) ---

#[verifier::bit_vector]
pub(crate) broadcast proof fn bit_union(a: u8, b: u8, m: u8)
    ensures #[trigger] ((a | b) & m) != 0 <==> (a & m) != 0 || (b & m) != 0,
{}

#[verifier::bit_vector]
proof fn bv_u64_set(w: u64, b: u32, j: u32)
    requires b < 64, j < 64,
    ensures
        (0u64 & (1u64 << j)) == 0,
        (((w | (1u64 << b)) & (1u64 << j)) != 0) == ((w & (1u64 << j)) != 0 || j == b),
{}

#[verifier::bit_vector]
proof fn bv_u64_clear(w: u64, b: u32, j: u32)
    requires b < 64, j < 64,
    ensures (((w & !(1u64 << b)) & (1u64 << j)) != 0) == ((w & (1u64 << j)) != 0 && j != b),
{}

#[verifier::bit_vector]
proof fn bv_bit_step(b: u32, k: u32)
    requires k < 32,
    ensures
        (b & sub(1u32 << 0u32, 1u32)) == 0,
        ((b & (1u32 << k)) != 0) == (((b >> k) & 1u32) == 1u32),
        k < 31 && (b & sub(1u32 << k, 1u32)) == 0 && (b & (1u32 << k)) == 0
            ==> (b & sub(1u32 << add(k, 1u32), 1u32)) == 0,
{}

#[verifier::bit_vector]
proof fn bv_clear_lowest(b: u32, bit: u32, j: u32)
    requires b != 0, bit < 32, (b & (1u32 << bit)) != 0, (b & sub(1u32 << bit, 1u32)) == 0, j < 32,
    ensures
        (b & sub(b, 1u32)) < b,
        (((b & sub(b, 1u32)) & (1u32 << j)) != 0) ==> (b & sub(b, 1u32)) != 0,
        (((b & sub(b, 1u32)) & (1u32 << j)) != 0) == ((b & (1u32 << j)) != 0 && j != bit),
{}

proof fn low_bits_zero(b: u32, k: u32)
    requires k < 32, forall |i: u32| i < k ==> ((#[trigger] (b >> i)) & 1u32) == 0u32,
    ensures (b & sub(1u32 << k, 1u32)) == 0,
    decreases k,
{
    if k == 0 { bv_bit_step(b, 0); }
    else { let p = (k - 1) as u32; low_bits_zero(b, p); assert(((b >> p) & 1u32) == 0u32); bv_bit_step(b, p); }
}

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
    bv_bit_step(a.bits, bit); low_bits_zero(a.bits, bit);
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

    pub(crate) open spec fn inserted(self, after: Self, index: usize, fresh: bool) -> bool {
        &&& fresh == !self.has(index)
        &&& !fresh ==> after == self
        &&& after.view() =~= self.view().insert(index)
        &&& self.words_len() <= after.words_len()
        &&& after.words_len() == self.words_len() || after.words_len() <= (index / 64) + 1
    }

    pub(crate) open spec fn removed(self, after: Self, index: usize, removed: bool) -> bool {
        &&& removed == self.has(index)
        &&& !removed ==> after == self
        &&& after.view() =~= self.view().remove(index)
        &&& after.words_len() <= self.words_len()
    }
}

proof fn lemma_bitmap_trim(a: Bitmap, b: Bitmap)
    requires a.words@.len() > 0, a.words@.last() == 0u64, b.words@ =~= a.words@.drop_last(),
    ensures b.view() =~= a.view(),
{
    assert forall |i: usize| #[trigger] b.view().contains(i) <==> a.view().contains(i) by {
        if i / 64 == b.words@.len() { bv_u64_set(0u64, 0u32, (i % 64) as u32); }
    }
}

proof fn lemma_bitmap_remove(a: Bitmap, b: Bitmap, index: usize, prior: u64)
    requires
        a.has(index),
        b.words@.len() == a.words@.len(),
        (index / 64) < a.words@.len(),
        prior == a.words@[(index / 64) as int],
        b.words@[(index / 64) as int] == (prior & !(1u64 << ((index % 64) as u32))),
        forall |k: int| 0 <= k < b.words@.len() && k != (index / 64) as int ==>
            #[trigger] b.words@[k] == a.words@[k],
    ensures a.removed(b, index, true),
{
    let w = index / 64;
    let bit = (index % 64) as u32;
    assert forall |i: usize| #[trigger] b.view().contains(i) <==> a.view().remove(index).contains(i) by {
        if i / 64 == w {
            let j = (i % 64) as u32;
            bv_u64_clear(prior, bit, j);
            assert((j == bit) == (i == index));
        }
    }
}

proof fn lemma_bitmap_insert(a: Bitmap, b: Bitmap, index: usize, prior: u64)
    requires
        !a.has(index),
        a.words@.len() <= b.words@.len(),
        (index / 64) < b.words@.len(),
        b.words@.len() == a.words@.len() || b.words@.len() <= (index / 64) + 1,
        prior == if (index / 64) < a.words@.len() { a.words@[(index / 64) as int] } else { 0u64 },
        b.words@[(index / 64) as int] == (prior | (1u64 << ((index % 64) as u32))),
        forall |k: int| 0 <= k < b.words@.len() && k != (index / 64) as int ==>
            #[trigger] b.words@[k] == if k < a.words@.len() { a.words@[k] } else { 0u64 },
    ensures a.inserted(b, index, true),
{
    let w = index / 64;
    let bit = (index % 64) as u32;
    assert forall |i: usize| #[trigger] b.view().contains(i) <==> a.view().insert(index).contains(i) by {
        let j = (i % 64) as u32;
        bv_u64_set(prior, bit, j);
        if i / 64 == w {
            assert((j == bit) == (i == index));
            if w >= a.words@.len() { assert(prior == 0u64); }
        }
    }
}
}
