/// Dense growable bitset over `u64` words.
#[derive(Clone, Debug, Default)]
pub(crate) struct Bitmap {
    words: Vec<u64>,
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
        let slot = word(&mut self.words, index / 64);
        let prior = *slot;
        *slot = prior ^ (1u64 << ((index % 64) as u32));
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires i<usize::MAX,ensures
    i<final(words)@.len(),*final(out)==final(words)@[i as int],
    *out==if i<old(words)@.len() { old(words)@[i as int] } else {0},
    forall |j:int| 0<=j<final(words)@.len() && i!=j ==> #[trigger] final(words)@[j]==if j<old(words)@.len(){old(words)@[j]}else{0}
))]
fn word(words: &mut Vec<u64>, i: usize) -> &mut u64 {
    if i >= words.len() {
        words.resize(i + 1, 0);
    }
    &mut words[i]
}
