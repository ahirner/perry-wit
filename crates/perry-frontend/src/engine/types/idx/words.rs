use super::{OriginId, OriginSetId, WordId};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::engine) struct OriginWord {
    pub(super) index: WordId,
    pub(super) bits: u32,
}

impl OriginWord {
    pub(in crate::engine) fn empty() -> Self {
        Self {
            index: WordId(0),
            bits: 0,
        }
    }

    pub(in crate::engine) fn one(id: OriginId) -> Self {
        Self {
            index: WordId(id.0 / u32::BITS),
            bits: 1 << (id.0 % u32::BITS),
        }
    }

    #[inline]
    pub(in crate::engine) fn is_empty(self) -> bool {
        self.bits == 0
    }

    #[inline]
    pub(in crate::engine) fn behind(self, rhs: Self) -> bool {
        self.is_empty() || self.index.0 < rhs.index.0
    }

    #[inline]
    pub(in crate::engine) fn exclude(&mut self, rhs: Self) {
        if self.index == rhs.index {
            self.bits &= !rhs.bits;
        }
    }

    #[inline]
    pub(in crate::engine) fn pop(&mut self) -> Option<OriginId> {
        if self.bits == 0 {
            return None;
        }
        let bit = self.bits.trailing_zeros();
        self.bits &= self.bits - 1;
        Some(OriginId(self.index.0 * u32::BITS + bit))
    }
}

pub(in crate::engine) const LEAF_WORDS: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::engine) enum OriginNode {
    Words {
        start: usize,
        end: usize,
    },
    Fork {
        pivot: u32,
        count: usize,
        left: OriginSetId,
        right: OriginSetId,
    },
}

impl OriginNode {
    #[inline]
    pub(in crate::engine) fn len(self) -> usize {
        match self {
            Self::Words { start, end } => end - start,
            Self::Fork { count, .. } => count,
        }
    }
}
