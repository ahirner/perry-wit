use super::{Idx, InstanceId, InvocationId};
use crate::engine::sorted::Rank;

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Reader {
    Body(InstanceId),
    Callback(InvocationId),
}

impl Rank for Reader {
    fn rank(self) -> u64 {
        match self {
            Self::Body(id) => id.index() as u64,
            Self::Callback(id) => (u32::MAX as u64) + 1 + id.index() as u64,
        }
    }
}

impl perry_mir::worklist::Key for Reader {
    type Index = usize;
    fn index(self) -> usize {
        match self {
            Self::Body(id) => 2 * id.index(),
            Self::Callback(id) => 2 * id.index() + 1,
        }
    }
}

pub(super) type Pending<B> = perry_mir::worklist::Worklist<Reader, B, true>;
pub(super) trait Marks: perry_mir::worklist::Marks<Reader> {}
impl<B: perry_mir::worklist::Marks<Reader>> Marks for B {}
