use super::{ClassId, Idx, InstanceId, InvocationId, LocId, TemplateId, Ty};
use crate::engine::types::{ExprIdx, InventoryId, NameId, OriginId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
    RegexWrite,
    BoxedCall,
    DynamicArray,
    DynamicElementWrite,
    SparseArrays,
}

impl DynamicSource {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.index()))]
    pub(super) fn index(self) -> usize {
        self as usize
    }
}

#[derive(Clone, Copy)]
pub(super) enum WriteKey<'a> {
    Name(&'a str),
    Symbol(Option<&'a str>),
    Text,
    Any,
}

#[derive(Clone, Copy, Default)]
pub(super) enum Conversions {
    #[default]
    Intrinsic,
    Observable,
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns WriteKey::Name(name).conversion()))]
pub(super) fn conversion_key(name: &str) -> bool {
    name == "toString" || name == "valueOf" || name == "__proto__"
}

impl Conversions {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns temporal || self is Intrinsic))]
    pub(super) fn direct(self, temporal: bool) -> bool {
        temporal || matches!(self, Self::Intrinsic)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(changed =>
        ensures final(self).direct(false) == (old(self).direct(false) && !key.conversion()),
            changed == (*old(self) != *final(self))))]
    pub(super) fn record(&mut self, key: WriteKey<'_>) -> bool {
        if matches!(self, Self::Observable) {
            return false;
        }
        let affects = match key {
            WriteKey::Name(name) => conversion_key(name),
            WriteKey::Symbol(Some(name)) => name == "toPrimitive",
            _ => true,
        };
        if affects {
            *self = Self::Observable;
        }
        affects
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Fact {
    Conversion,
    Source(DynamicSource),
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
}

/// The number of [Fact] kinds.
pub(super) const KINDS: usize = 16;

impl Reader {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.priority()))]
    pub(super) fn priority(self) -> u64 {
        match self {
            Self::Body(id) => id.index() as u64,
            Self::Callback(id) => (u32::MAX as u64 + 1) + id.index() as u64,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns current(Some(site), site.0)))]
    pub(super) fn at(site: (InstanceId, Option<Point>)) -> Self {
        match site.1 {
            Some(Point::Invocation(call)) => Self::Callback(call),
            _ => Self::Body(site.0),
        }
    }
}

impl Fact {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(address), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires usize::BITS == 64,
        ensures out == self.address(), out.0 < KINDS, out.1 < usize::MAX))]
    pub(super) fn key(self) -> (usize, usize) {
        match self {
            Self::Flag(Flag::Escape(id)) => (0, id.index()),
            Self::Conversion => (15, 0),
            Self::Storage(id) => (1, id.index()),
            Self::Flag(Flag::Dynamic(id)) => (2, id.index()),
            Self::Flag(Flag::EscapedConstructor(id)) => (3, id.0 as usize),
            Self::Flag(Flag::Identity(id)) => (4, id.index()),
            Self::Source(source) => (5, source.index()),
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
