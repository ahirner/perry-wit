use super::materialize;

/// Dense growable bitset over `u64` words.
#[derive(Clone, Debug, Default)]
pub(crate) struct Bitmap {
    words: Vec<u64>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns 0u64))]
fn empty_word() -> u64 {
    0
}

impl Bitmap {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.has(index)))]
    pub(crate) fn contains(&self, index: usize) -> bool {
        let word = index / 64;
        let bit = (index % 64) as u32;
        word < self.words.len() && (self.words[word] & (1u64 << bit)) != 0
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(fresh => ensures old(self).updated(*final(self), index, true, fresh)))]
    pub(crate) fn insert(&mut self, index: usize) -> bool {
        self.set(index, true)
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(removed => ensures old(self).updated(*final(self), index, false, removed)))]
    pub(crate) fn remove(&mut self, index: usize) -> bool {
        self.set(index, false)
    }

    // IDs remain allocated across waves. Clearing a mark leaves the word in place for reactivation.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(changed => ensures old(self).updated(*final(self), index, present, changed)))]
    fn set(&mut self, index: usize, present: bool) -> bool {
        if self.contains(index) == present {
            return false;
        }
        let slot = materialize(&mut self.words, index / 64, empty_word);
        let prior = *slot;
        *slot = prior ^ (1u64 << ((index % 64) as u32));
        proof! { flip(*old(self), *self, index, present, prior); }
        true
    }
}
