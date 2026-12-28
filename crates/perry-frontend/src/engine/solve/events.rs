use super::{InstanceId, InvocationId};
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Reader {
    Body(InstanceId),
    Callback(InvocationId),
}
