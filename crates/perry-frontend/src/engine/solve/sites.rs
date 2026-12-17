use super::{
    BoxedId, InstanceId, InvocationId, LocId, LocalIdx, Provenance, Runtime, Value,
    property::Property,
};
use crate::engine::types::{EdgeId, ExprIdx};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ArgumentPack {
    All,
    Rest { first: u32, slot: LocId },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Operation<H> {
    Expression(ExprIdx),
    Pair(ExprIdx),
    Results(ExprIdx),
    Keyed(ExprIdx, Property),
    Invocation(InvocationId),
    Settler(BoxedId),
    Bound(ExprIdx),
    Binding(LocalIdx),
    External(LocalIdx),
    Generated(Option<ExprIdx>, Runtime),
    Recursive,
    Step(ExprIdx),
    Pack(ArgumentPack),
    Builtin(H, Option<ExprIdx>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Role {
    Call(usize),
    Construct(usize),
    BoundCall,
    BoundConstruct,
    Get(Property),
    Set(Property),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Site<H> {
    pub(super) owner: InstanceId,
    pub(super) operation: Operation<H>,
    pub(super) context: Option<(EdgeId, Option<EdgeId>)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<H> Site<H> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(Site{owner,operation,context:None})))]
    pub(super) fn new(owner: InstanceId, operation: Operation<H>) -> Self {
        Self {
            owner,
            operation,
            context: None,
        }
    }
}

#[derive(Copy)]
pub(super) struct Actuals<'a, H: Copy> {
    pub(super) site: Site<H>,
    pub(super) receiver: Provenance,
    pub(super) function: Provenance,
    pub(super) reject: Option<Provenance>,
    pub(super) args: &'a [Value],
    pub(super) spread: Option<usize>,
}

impl<H: Copy> Clone for Actuals<'_, H> {
    fn clone(&self) -> Self {
        *self
    }
}
