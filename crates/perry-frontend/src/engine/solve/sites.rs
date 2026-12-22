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
    Construct,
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

/// An array spread stands for any number of arguments. Only the prefix has fixed positions.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures (out.0@, out.1) == crate::protocol::positions(args, spread)))]
pub(super) fn supplied<T>(args: &[T], spread: Option<usize>) -> (&[T], Option<usize>) {
    match spread {
        Some(i) => (&args[..i.min(args.len())], None),
        None => (args, Some(args.len())),
    }
}

impl<'a, H: Copy> Actuals<'a, H> {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns Self::unbound(site, args)))]
    pub(super) fn plain(site: Site<H>, args: &'a [Value]) -> Self {
        Self {
            site,
            args,
            receiver: Provenance::EMPTY,
            function: Provenance::EMPTY,
            spread: None,
            reject: None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.resolved(role, call, out)))]
    pub(super) fn resolve(self, role: Role, call: Option<PropertyCall>) -> (Edge<H>, Effect<'a>) {
        let edge = Edge {
            caller: self.site.owner,
            operation: self.site.operation,
            role,
        };
        let (fixed, count) = supplied(self.args, self.spread);
        let key = if fixed.len() > 1 {
            fixed[1].ty
        } else {
            Ty::DYNAMIC
        };
        let effect = match call {
            Some(PropertyCall::Get) => Effect::Read(key),
            Some(PropertyCall::Set) => Effect::Write(key),
            Some(PropertyCall::Assign) if count.is_none() => Effect::Write(Ty::DYNAMIC),
            Some(PropertyCall::Assign) if fixed.len() > 1 => Effect::Sources(&fixed[1..]),
            Some(PropertyCall::Assign) | None => Effect::Sources(&[]),
        };
        (edge, effect)
    }
}
