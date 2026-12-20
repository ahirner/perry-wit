use super::{ClassId, Idx, InstanceId, InvocationId, LocId, TemplateId, Ty};
use crate::engine::types::{ExprIdx, InventoryId, NameId, OriginId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Reader {
    Body(InstanceId),
    Callback(InvocationId),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Point {
    Expression(ExprIdx),
    Invocation(InvocationId),
}

/// Dynamic values and writes that can change the protocol used by reflective reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum DynamicSource {
    CallableProperty,
    PrototypeConversion,
    IteratorProtocol,
    ThenWrite,
    ConversionWrite,
    RegexWrite,
    BoxedCall,
    DynamicArray,
    DynamicElementWrite,
    SparseArrays,
}

impl DynamicSource {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.index()))]
    pub(super) fn index(self) -> usize {
        self as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Fact {
    Flag(Flag),
    Storage(LocId),
    Inventory(InventoryId),
    Origin(OriginId),
    Effects(InstanceId),
    Prototypes(InstanceId),
    Writes(Reader),
    EscapedAccessor(Option<NameId>),
    ClassInstances(ClassId),
    Exception(Ty),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Flag {
    Escape(TemplateId),
    /// The template's function values are dynamic objects from their creation.
    Dynamic(TemplateId),
    /// The class constructor itself escaped as a dynamic value.
    EscapedConstructor(ClassId),
    /// The closure template's values are compared with each other, so each evaluation allocates
    /// an environment that identifies it, even without captures.
    Identity(TemplateId),
    Source(DynamicSource),
}

/// The number of [Fact] kinds.
pub(super) const KINDS: usize = 15;

impl Point {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns current(Some((owner, Some(self))), owner)))]
    pub(super) fn reader(self, owner: InstanceId) -> Reader {
        match self {
            Self::Expression(_) => Reader::Body(owner),
            Self::Invocation(call) => Reader::Callback(call),
        }
    }
}

impl Fact {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(address), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires usize::BITS == 64,
        ensures out == self.address(), out.0 < KINDS, out.1 < usize::MAX,
    ))]
    pub(super) fn key(self) -> (usize, usize) {
        match self {
            Self::Flag(Flag::Escape(id)) => (0, id.index()),
            Self::Storage(id) => (1, id.index()),
            Self::Flag(Flag::Dynamic(id)) => (2, id.index()),
            Self::Flag(Flag::EscapedConstructor(id)) => (3, id.0 as usize),
            Self::Flag(Flag::Identity(id)) => (4, id.index()),
            Self::Flag(Flag::Source(source)) => (5, source.index()),
            Self::Exception(ty) => (6, ty.index()),
            Self::Origin(id) => (7, id.index()),
            Self::Effects(id) => (8, id.index()),
            Self::Prototypes(id) => (14, id.index()),
            Self::EscapedAccessor(None) => (9, 0),
            Self::EscapedAccessor(Some(id)) => (9, id.index() + 1),
            Self::ClassInstances(id) => (10, id.0 as usize),
            Self::Inventory(id) => (11, id.index()),
            Self::Writes(Reader::Body(id)) => (12, id.index()),
            Self::Writes(Reader::Callback(id)) => (13, id.index()),
        }
    }
}
