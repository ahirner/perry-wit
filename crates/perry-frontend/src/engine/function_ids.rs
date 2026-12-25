use super::BitSet;

/// The ids of all functions that are emitted. The source uses ids up to the first `last`.
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(super) struct FunctionIds {
    last: u32,
    given: BitSet,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FunctionIds {
    #[cfg_attr(verus_keep_ghost, verus_spec(ids => ensures ids.sound(), ids.last() == last))]
    pub(super) fn after(last: u32) -> Self {
        Self {
            last,
            given: BitSet::default(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).sound(), original matches Some(id) ==> id <= old(self).last(), ensures final(self).sound(), final(self).last() >= old(self).last(), out matches Some(id) ==> final(self).gives(old(self), id)))]
    pub(super) fn next(&mut self, original: Option<u32>) -> Option<u32> {
        if let Some(id) = original {
            return Some(id);
        }
        self.last = self.last.checked_add(1)?;
        self.given.insert(self.last as usize);
        Some(self.last)
    }
}
