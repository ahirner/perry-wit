use super::{ClassId, Idx, InstanceId, InvocationId, LocId, TemplateId, Ty};
use crate::engine::types::{ExprIdx, InventoryId, NameId, OriginId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Reader {
    Body(InstanceId),
    Callback(InvocationId),
    Name(OriginId),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Point {
    Expression(ExprIdx),
    Invocation(InvocationId),
    Name(OriginId),
}

/// Dynamic values and writes that can change the protocol used by reflective reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum DynamicSource {
    CallableProperty,
    PrototypeConversion,
    DynamicIterable,
    BoxedCall,
    DynamicArray,
    DynamicElementWrite,
    SparseArrays,
    ReconfiguredArray,
    /// Some object has a prototype that a write set.
    AssignedPrototype,
}

impl DynamicSource {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.index()))]
    pub(super) fn index(self) -> usize {
        self as usize
    }
}

pub(super) const CONVERSION_KEYS: [&str; 3] = ["toString", "valueOf", "__proto__"];

pub(super) fn conversion_key(name: &str) -> bool {
    CONVERSION_KEYS.contains(&name)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Fact {
    Source(DynamicSource),
    Flag(Flag),
    Storage(LocId),
    Object(Ty),
    Inventory(InventoryId),
    Origin(OriginId),
    /// What a body writes, as its callers see it.
    Effects(InstanceId),
    /// What a body takes from its callers, and which promise its call settles.
    Interface(InstanceId),
    /// The writes of unknown code.
    Residual,
    Writes(Reader),
    Property(Option<NameId>),
    ClassInstances(ClassId),
    Exception(Ty),
    ReachedPrototype(u8),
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
    /// The program assigns the property to a class instance that declares no such field.
    Assigned(NameId),
}

/// The number of [Fact] kinds.
pub(super) const KINDS: usize = 20;

impl Reader {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.index()))]
    pub(super) fn index(self) -> usize {
        match self {
            Self::Body(id) => 3 * id.index(),
            Self::Callback(id) => 3 * id.index() + 1,
            Self::Name(id) => 3 * id.index() + 2,
        }
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns crate::subscriptions::evaluating(site)))]
    pub(super) fn at(site: (InstanceId, Option<Point>)) -> Self {
        match site.1 {
            Some(Point::Invocation(call)) => Self::Callback(call),
            Some(Point::Name(id)) => Self::Name(id),
            _ => Self::Body(site.0),
        }
    }
}

impl Fact {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(k => ensures k == self.key(), k.0 < KINDS, k.1 <= u32::MAX + 1))]
    pub(super) fn key(self) -> (usize, usize) {
        match self {
            Self::Flag(Flag::Escape(id)) => (0, id.index()),
            Self::Storage(id) => (1, id.index()),
            Self::Object(ty) => (17, ty.index()),
            Self::Flag(Flag::Dynamic(id)) => (2, id.index()),
            Self::Flag(Flag::EscapedConstructor(id)) => (3, id.0 as usize),
            Self::Flag(Flag::Identity(id)) => (4, id.index()),
            Self::Flag(Flag::Assigned(name)) => (16, name.index()),
            Self::Source(source) => (5, source.index()),
            Self::Exception(ty) => (6, ty.index()),
            Self::ReachedPrototype(home) => (15, home as usize),
            Self::Origin(id) => (7, id.index()),
            Self::Effects(id) => (8, id.index()),
            Self::Interface(id) => (18, id.index()),
            Self::Residual => (19, 0),
            Self::Property(None) => (9, 0),
            Self::Property(Some(id)) => (9, id.index() + 1),
            Self::ClassInstances(id) => (10, id.0 as usize),
            Self::Inventory(id) => (11, id.index()),
            Self::Writes(Reader::Body(id)) => (12, id.index()),
            Self::Writes(Reader::Callback(id)) => (13, id.index()),
            Self::Writes(Reader::Name(id)) => (14, id.index()),
        }
    }
}
