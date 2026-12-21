use super::materialize;

/// Dense growable bitset over `u64` words.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Bitmap {
    words: Vec<u64>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns 0u64))]
fn empty_word() -> u64 {
    0
}

impl Bitmap {
    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.has(index)))]
    pub(crate) fn contains(&self, index: usize) -> bool {
        let word = index / 64;
        let bit = (index % 64) as u32;
        word < self.words.len() && (self.words[word] & (1u64 << bit)) != 0
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(fresh => ensures old(self).inserted(*final(self), index, fresh)))]
    pub(crate) fn insert(&mut self, index: usize) -> bool {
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

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(removed => ensures old(self).removed(*final(self), index, removed)))]
    pub(crate) fn remove(&mut self, index: usize) -> bool {
        let word = index / 64;
        if word >= self.words.len() {
            return false;
        }
        let mask = 1u64 << ((index % 64) as u32);
        let prior = self.words[word];
        if (prior & mask) == 0 {
            return false;
        }
        self.words[word] = prior & !mask;
        proof! { lemma_bitmap_remove(*old(self), *self, index, prior); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.view() =~= old(self).view().remove(index), self.words_len() <= old(self).words_len(), decreases self.words@.len()))]
        while !self.words.is_empty() && self.words[self.words.len() - 1] == 0 {
            proof_decl! { let ghost prev = *self; }
            self.words.pop();
            proof! { lemma_bitmap_trim(prev, *self); }
        }
        true
    }
}
