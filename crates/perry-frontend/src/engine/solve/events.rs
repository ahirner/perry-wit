use super::{Idx, InstanceId, InvocationId};
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Reader {
    Body(InstanceId),
    Callback(InvocationId),
}

impl Reader {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.index()))]
    pub(super) fn index(self) -> usize {
        match self {
            Self::Body(id) => 2 * id.index(),
            Self::Callback(id) => 2 * id.index() + 1,
        }
    }
}
