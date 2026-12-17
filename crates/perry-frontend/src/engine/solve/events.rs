use super::{ClassId, Idx, InstanceId, InvocationId, LocId, Reader, TemplateId, Ty};
use crate::engine::types::{ExprIdx, InventoryId, NameId, OriginId};
use perry_mir::ValueKind;

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Point {
    Expression(ExprIdx),
    Invocation(InvocationId),
}

/// Dynamic values and writes that can change the protocol used by reflective reads.
#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum DynamicSource {
    CallableProperty,
    DateValue,
    IteratorProtocol,
    ThenWrite,
    BoxedCall,
    DynamicArray,
    DynamicElementWrite,
    SparseArrays,
    /// Includes writes through known allocations, for readers without an origin.
    IteratorWrite(ValueKind),
    /// A write whose receiver could be any allocation of this kind.
    UnknownIteratorWrite(ValueKind),
}

macro_rules! source_index {
    ($source:expr) => {
        match $source {
            Self::CallableProperty => 0,
            Self::DateValue => 1,
            Self::IteratorProtocol => 2,
            Self::ThenWrite => 3,
            Self::BoxedCall => 4,
            Self::DynamicArray => 5,
            Self::DynamicElementWrite => 6,
            Self::SparseArrays => 7,
            Self::IteratorWrite(kind) => 8 + 2 * kind as usize,
            Self::UnknownIteratorWrite(kind) => 9 + 2 * kind as usize,
        }
    };
}

impl DynamicSource {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures out==self.bit(),
    ))]
    pub(super) fn index(self) -> usize {
        source_index!(self)
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Fact {
    Flag(Flag),
    Storage(LocId),
    Inventory(InventoryId),
    Origin(OriginId),
    Effects(InstanceId),
    Writes(Reader),
    EscapedAccessor(Option<NameId>),
    ClassInstances(ClassId),
    Exception(Ty),
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const KINDS: usize = 14;

macro_rules! fact_row {
    ($fact:expr,$id:ident,$bit:ident) => {
        match $fact {
            Self::Flag(Flag::Escape(id)) => (0, id.$id()),
            Self::Storage(id) => (1, id.$id()),
            Self::Flag(Flag::Dynamic(id)) => (2, id.$id()),
            Self::Flag(Flag::EscapedConstructor(id)) => (3, id.0 as usize),
            Self::Flag(Flag::Identity(id)) => (4, id.$id()),
            Self::Flag(Flag::Source(source)) => (5, source.$bit()),
            Self::Exception(ty) => (6, ty.$id()),
            Self::Origin(id) => (7, id.$id()),
            Self::Effects(id) => (8, id.$id()),
            Self::EscapedAccessor(None) => (9, 0),
            Self::EscapedAccessor(Some(id)) => (9, id.$id() + 1),
            Self::ClassInstances(id) => (10, id.0 as usize),
            Self::Inventory(id) => (11, id.$id()),
            Self::Writes(Reader::Body(id)) => (12, id.$id()),
            Self::Writes(Reader::Callback(id)) => (13, id.$id()),
        }
    };
}

impl Point {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures out == crate::subscriptions::current(Some((owner,Some(self))),owner),
    ))]
    pub(super) fn reader(self, owner: InstanceId) -> Reader {
        match self {
            Self::Expression(_) => Reader::Body(owner),
            Self::Invocation(call) => Reader::Callback(call),
        }
    }
}

impl Fact {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires usize::BITS==64,
        ensures (out.0 as int,out.1 as int)==self.address(),out.0<KINDS,out.1<usize::MAX,
    ))]
    pub(super) fn key(self) -> (usize, usize) {
        fact_row!(self, index, index)
    }
}
