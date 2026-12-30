use super::{ClassId, Idx, InstanceId, LocId, TemplateId, Ty};
use crate::engine::types::NameId;

/// Dynamic values and writes that can change the protocol used by reflective reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum DynamicSource {
    CallableProperty,
    PrototypeConversion,
    DynamicIterable,
    BoxedCall,
    SparseArrays,
}

impl DynamicSource {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.index()))]
    pub(super) fn index(self) -> usize {
        self as usize
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) const CONVERSION_KEYS: [&str; 3] = ["toString", "valueOf", "__proto__"];

#[cfg(not(verus_keep_ghost))]
pub(super) fn conversion_key(name: &str) -> bool {
    CONVERSION_KEYS.contains(&name)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Fact {
    Source(DynamicSource),
    Flag(Flag),
    Storage(LocId),
    Object(Ty),
    /// The edits of an object, and whether dynamic code can hold it.
    Edits(Ty),
    /// The writes of a function and of those that it calls.
    Effects(InstanceId),
    /// The writes and the calls of each expression in a function.
    Writes(InstanceId),
    Property(Option<NameId>),
    /// The published edits under any key.
    Published,
    ClassInstances(ClassId),
    Exception(Ty),
    ReachedPrototype(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
pub(super) const KINDS: usize = 16;

impl Fact {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(k => ensures k == self.key(), k.0 < KINDS, k.1 <= u32::MAX + 1))]
    pub(super) fn key(self) -> (usize, usize) {
        match self {
            Self::Flag(Flag::Escape(id)) => (0, id.index()),
            Self::Storage(id) => (1, id.index()),
            Self::Object(ty) => (15, ty.index()),
            Self::Flag(Flag::Dynamic(id)) => (2, id.index()),
            Self::Flag(Flag::EscapedConstructor(id)) => (3, id.0 as usize),
            Self::Flag(Flag::Identity(id)) => (4, id.index()),
            Self::Flag(Flag::Assigned(name)) => (14, name.index()),
            Self::Source(source) => (5, source.index()),
            Self::Exception(ty) => (6, ty.index()),
            Self::ReachedPrototype(home) => (13, home as usize),
            Self::Edits(ty) => (7, ty.index()),
            Self::Effects(id) => (8, id.index()),
            Self::Property(None) => (9, 0),
            Self::Property(Some(id)) => (9, id.index() + 1),
            Self::ClassInstances(id) => (10, id.0 as usize),
            Self::Published => (11, 0),
            Self::Writes(id) => (12, id.index()),
        }
    }
}
