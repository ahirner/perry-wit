use super::{
    BoxedId, InstanceId, InvocationId, LocId, LocalIdx, Runtime, Value,
    property::{Property, Selector},
};
use crate::engine::{
    boundary::Home,
    types::{EdgeId, ExprIdx, Ty, TyKind, TypeTable},
};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Invocation {
    Boxed,
    /// A `runtime.ts` function boxed as a built-in member, whose body runs as source code does:
    /// it calls guest hooks, and its reflective reads are observed.
    Builtin,
    /// A directly called built-in member specialized to its source arguments.
    Member,
    Function,
}

impl Invocation {
    pub(super) fn runs_natively(self, runtime: bool) -> bool {
        runtime && !matches!(self, Self::Builtin | Self::Member)
    }

    /// Whether the instance is called through the boxed dispatcher, with dynamic arguments.
    pub(crate) fn boxed(self) -> bool {
        matches!(self, Self::Boxed | Self::Builtin)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ArgumentPack {
    All,
    Rest { first: u32, slot: LocId },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Operation {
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
    MapValue,
    Builtin(Home, Option<ExprIdx>),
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
pub(super) struct Site {
    pub(super) owner: InstanceId,
    pub(super) operation: Operation,
    pub(super) context: Option<(EdgeId, Option<EdgeId>)>,
}

impl Site {
    pub(super) fn new(owner: InstanceId, operation: Operation) -> Self {
        Self {
            owner,
            operation,
            context: None,
        }
    }
}

pub(super) use super::binding::{Actuals, supplied};

#[derive(Clone, Copy)]
pub(in crate::engine) enum PropertyCall {
    Get,
    Set,
    Assign,
    MapGet,
    MapSet,
    SetAdd,
}

impl PropertyCall {
    pub(super) fn write_slot(self, position: usize) -> Option<Selector> {
        match (self, position) {
            (Self::MapSet | Self::SetAdd, 0) => Some(Selector::CollectionKey),
            (Self::MapSet, 1) => Some(Selector::CollectionValue),
            _ => None,
        }
    }

    pub(super) fn write_context(
        self,
        types: &TypeTable,
        receiver: Ty,
        inputs: &(Vec<Ty>, Option<usize>),
    ) -> Option<Ty> {
        let position = supplied(&inputs.0, inputs.1).1?;
        self.write_slot(position)?;
        let TyKind::Generic { args, .. } = types.kind(receiver) else {
            return None;
        };
        types.literal_context(*types.ty_slice(args).get(position)?)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Edge {
    pub(super) caller: InstanceId,
    pub(super) operation: Operation,
    pub(super) role: Role,
}

pub(super) enum Effect<'a> {
    Read(Ty),
    Write(Ty),
    Sources(&'a [Value]),
}

impl<'a> Actuals<'a> {
    pub(super) fn resolve(self, role: Role, call: Option<PropertyCall>) -> (Edge, Effect<'a>) {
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
            _ => Effect::Sources(&[]),
        };
        (edge, effect)
    }
}
