use super::materialize;

/// Dense growable bitset over `u64` words.
#[derive(Clone, Debug, Default)]
pub(crate) struct Bitmap {
    words: Vec<u64>,
}

fn empty_word() -> u64 {
    0
}

impl Bitmap {
    #[inline]
    pub(crate) fn contains(&self, index: usize) -> bool {
        let word = index / 64;
        let bit = (index % 64) as u32;
        word < self.words.len() && (self.words[word] & (1u64 << bit)) != 0
    }

    #[inline]
    pub(crate) fn insert(&mut self, index: usize) -> bool {
        self.set(index, true)
    }

    #[inline]
    pub(crate) fn remove(&mut self, index: usize) -> bool {
        self.set(index, false)
    }

    // IDs remain allocated across waves. Clearing a mark leaves the word in place for reactivation.
    #[inline]
    fn set(&mut self, index: usize, present: bool) -> bool {
        if self.contains(index) == present {
            return false;
        }
        let slot = materialize(&mut self.words, index / 64, empty_word);
        let prior = *slot;
        *slot = prior ^ (1u64 << ((index % 64) as u32));
        true
    }
}
