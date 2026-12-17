use super::{OriginId, OriginSetId, WordId};

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::engine) struct OriginWord {
    pub(super) index: WordId,
    pub(super) bits: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OriginWord {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.valid(),out.remaining()==0,forall|p:OriginId|!out.has(p),
    ))]
    pub(in crate::engine) fn empty() -> Self {
        Self {
            index: WordId(0),
            bits: 0,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.valid(),out.block()==id.0/32,0<out.remaining()<=32,out.bits==1u32<<((id.0%32) as u32),out.bits!=0,forall|p:OriginId| #[trigger] out.has(p)==(id==p),
    ))]
    pub(in crate::engine) fn one(id: OriginId) -> Self {
        proof! {singleton(id);}
        Self {
            index: WordId(id.0 / u32::BITS),
            bits: 1 << (id.0 % u32::BITS),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out==(self.remaining()==0),
    ))]
    #[inline]
    pub(in crate::engine) fn is_empty(self) -> bool {
        self.bits == 0
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out==(self.remaining()==0 || self.block()<rhs.block()),
    ))]
    #[inline]
    pub(in crate::engine) fn behind(self, rhs: Self) -> bool {
        self.is_empty() || self.index.0 < rhs.index.0
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).valid(),
        ensures final(self).valid(),final(self).remaining()<=32,final(self).block()==old(self).block(),
            forall|p:OriginId| #[trigger] final(self).has(p)==(old(self).has(p) && !rhs.has(p)),
    ))]
    #[inline]
    pub(in crate::engine) fn exclude(&mut self, rhs: Self) {
        if self.index == rhs.index {
            self.bits &= !rhs.bits;
            proof! {subtracted(*old(self),rhs,*self);}
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).valid(),
        ensures old(self).removed(*final(self),out),
    ))]
    #[inline]
    pub(in crate::engine) fn pop(&mut self) -> Option<OriginId> {
        if self.bits == 0 {
            return None;
        }
        let bit = self.bits.trailing_zeros();
        self.bits &= self.bits - 1;
        proof! {lowest(*old(self),*self,bit);}
        Some(OriginId(self.index.0 * u32::BITS + bit))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::engine) const LEAF_WORDS: usize = 16;

#[cfg_attr(verus_keep_ghost, derive(Structural))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires self.size()>=0,
        ensures out==self.size(),
    ))]
    #[inline]
    pub(in crate::engine) fn len(self) -> usize {
        match self {
            Self::Words { start, end } => end - start,
            Self::Fork { count, .. } => count,
        }
    }
}
