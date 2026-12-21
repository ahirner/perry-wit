use super::materialize;

/// Dense growable bitset over `u64` words.
#[derive(Default)]
pub(in crate::engine) struct Bitmap {
    words: Vec<u64>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns 0u64))]
fn empty_word() -> u64 {
    0
}

impl Bitmap {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.has(index)))]
    pub(in crate::engine) fn contains(&self, index: usize) -> bool {
        let word = index / 64;
        let bit = (index % 64) as u32;
        word < self.words.len() && (self.words[word] & (1u64 << bit)) != 0
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(fresh => ensures old(self).inserted(*final(self), index, fresh)))]
    pub(in crate::engine) fn insert(&mut self, index: usize) -> bool {
        let word = index / 64;
        let bit = (index % 64) as u32;
        let mask = 1u64 << bit;
        if word < self.words.len() && (self.words[word] & mask) != 0 {
            return false;
        }
        let slot = materialize(&mut self.words, word, empty_word);
        let prior = *slot;
        *slot = prior | mask;
        proof! { lemma_bitmap_insert(*old(self), *self, index, prior); }
        true
    }
}
