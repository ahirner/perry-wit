use super::{
    BoxedId, InstanceId, InvocationId, LocId, LocalIdx, Provenance, Runtime, Value,
    property::Property,
};
use crate::engine::types::{EdgeId, ExprIdx, Ty};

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

impl<H> Site<H> {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns (Site { owner, operation, context: None })))]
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

#[derive(Clone, Copy)]
pub(in crate::engine) enum PropertyCall {
    Get,
    Set,
    Assign,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Edge<H> {
    pub(super) caller: InstanceId,
    pub(super) operation: Operation<H>,
    pub(super) role: Role,
}

pub(super) enum Effect<'a> {
    Read(Ty),
    Write(Ty),
    Sources(&'a [Value]),
}

impl<'a, H: Copy> Actuals<'a, H> {
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures result.0 == (Edge { caller: self.site.owner, operation: self.site.operation, role }),
            ({
                let key = if self.args.len() > 1 && (self.spread.is_none() || self.spread.unwrap() > 1) {
                    self.args[1].ty
                } else { Ty::DYNAMIC };
                match call {
                    None => result.1 matches Effect::Sources(s) && s.len() == 0,
                    Some(PropertyCall::Get) => result.1 == Effect::Read(key),
                    Some(PropertyCall::Set) => result.1 == Effect::Write(key),
                    Some(PropertyCall::Assign) => if self.spread.is_some() { result.1 == Effect::Write(Ty::DYNAMIC) }
                        else { result.1 matches Effect::Sources(s)
                            && s@ == self.args@.skip(if self.args.len() == 0 { 0 } else { 1 }) },
                }
            }),
    ))]
    pub(super) fn resolve(self, role: Role, call: Option<PropertyCall>) -> (Edge<H>, Effect<'a>) {
        let edge = Edge {
            caller: self.site.owner,
            operation: self.site.operation,
            role,
        };
        let key = if self.args.len() > 1 && !matches!(self.spread, Some(0 | 1)) {
            self.args[1].ty
        } else {
            Ty::DYNAMIC
        };
        let effect = match call {
            Some(PropertyCall::Get) => Effect::Read(key),
            Some(PropertyCall::Set) => Effect::Write(key),
            Some(PropertyCall::Assign) if self.spread.is_some() => Effect::Write(Ty::DYNAMIC),
            Some(PropertyCall::Assign) if self.args.len() > 1 => Effect::Sources(&self.args[1..]),
            Some(PropertyCall::Assign) | None => Effect::Sources(&[]),
        };
        (edge, effect)
    }
}
