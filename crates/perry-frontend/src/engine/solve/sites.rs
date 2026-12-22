use super::{
    BoxedId, InstanceId, InvocationId, LocId, LocalIdx, Provenance, Runtime, Value,
    property::{Property, Selector},
};
use crate::engine::types::{EdgeId, ExprIdx, Form, Ty, TypeStore};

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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns runtime && !(self is Builtin || self is Member)))]
    pub(super) fn runs_natively(self, runtime: bool) -> bool {
        runtime && !matches!(self, Self::Builtin | Self::Member)
    }

    /// Whether the instance is called through the boxed dispatcher, with dynamic arguments.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self is Boxed || self is Builtin))]
    pub(crate) fn boxed(self) -> bool {
        matches!(self, Self::Boxed | Self::Builtin)
    }
}

pub(super) struct Writer {
    pub invocation: Invocation,
    pub runtime: bool,
    pub constructor: bool,
}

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
    MapValue,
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
    MapGet,
    MapSet,
    SetAdd,
}

impl PropertyCall {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.column(position as int)))]
    pub(super) fn write_slot(self, position: usize) -> Option<Selector> {
        match (self, position) {
            (Self::MapSet | Self::SetAdd, 0) => Some(Selector::CollectionKey),
            (Self::MapSet, 1) => Some(Selector::CollectionValue),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires types.valid(receiver),
        types.tag(receiver) matches Form::Generic { args, .. } ==> types.lists().contains_key(args),
        returns self.context(types, receiver, inputs.0@, inputs.1)))]
    pub(super) fn write_context<T: TypeStore>(
        self,
        types: &T,
        receiver: Ty,
        inputs: &(Vec<Ty>, Option<usize>),
    ) -> Option<Ty> {
        let position = supplied(&inputs.0, inputs.1).1?;
        self.write_slot(position)?;
        let Form::Generic { args, .. } = types.inspect(receiver) else {
            return None;
        };
        types.ty_slice(args).get(position).copied()
    }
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
            _ => Effect::Sources(&[]),
        };
        (edge, effect)
    }
}
