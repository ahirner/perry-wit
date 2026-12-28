pub(super) use super::binding::Actuals;
use super::{InstanceId, LocId};
use crate::engine::types::ExprIdx;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ArgumentPack {
    All,
    Rest { first: u32, slot: LocId },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Site {
    pub(super) owner: InstanceId,
    pub(super) expression: ExprIdx,
}
