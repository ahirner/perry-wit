use super::{
    InventoryId,
    property::{Part, Property, Selector},
};
use crate::engine::{
    relation::{Binding, Flow, Register},
    types::{NameId, OriginId, TypeTable},
};

/// Projected HIR operands still name registers in one body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Member {
    PropertyGet {
        object: Register,
        property: NameId,
        result: Register,
    },
    IndexGet {
        object: Register,
        index: Register,
        result: Register,
    },
    PutValueSet {
        target: Register,
        key: Register,
        value: Register,
        receiver: Register,
    },
    Define {
        object: Register,
        part: Part,
        key: Property,
        value: Register,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Key {
    Fixed(Property),
    Computed(InventoryId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Port {
    Read(InventoryId),
    Write(InventoryId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) struct Reference {
    pub(super) base: InventoryId,
    pub(super) receiver: InventoryId,
    pub(super) key: Key,
    pub(super) part: Part,
    pub(super) port: Port,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) struct Access {
    pub(super) object: OriginId,
    pub(super) property: Selector,
    pub(super) port: Port,
}

impl Member {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.resolves(frame.places@,out)))]
    pub(super) fn bind(self, frame: &Binding<'_, InventoryId>) -> Option<Reference> {
        let reg = frame.places;
        let (base, receiver, key, part, port) = match self {
            Self::PropertyGet {
                object,
                property,
                result,
            } => (
                object,
                object,
                Key::Fixed(Property::Field(property)),
                Part::Data,
                Port::Read(*reg.get(result)?),
            ),
            Self::IndexGet {
                object,
                index,
                result,
            } => (
                object,
                object,
                Key::Computed(*reg.get(index)?),
                Part::Data,
                Port::Read(*reg.get(result)?),
            ),
            Self::PutValueSet {
                target,
                key,
                value,
                receiver,
            } => (
                target,
                receiver,
                Key::Computed(*reg.get(key)?),
                Part::Data,
                Port::Write(*reg.get(value)?),
            ),
            Self::Define {
                object,
                part,
                key,
                value,
            } => (
                object,
                object,
                Key::Fixed(key),
                part,
                Port::Write(*reg.get(value)?),
            ),
        };
        Some(Reference {
            base: *reg.get(base)?,
            receiver: *reg.get(receiver)?,
            key,
            part,
            port,
        })
    }
}

impl Reference {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.owner()))]
    pub(super) fn storage(self) -> InventoryId {
        match self.port {
            Port::Read(_) => self.base,
            Port::Write(_) => self.receiver,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.projects(object,key,out)))]
    pub(super) fn access(self, object: OriginId, key: Property) -> Access {
        let property = match self.key {
            Key::Fixed(k) => k,
            Key::Computed(_) => key,
        };
        Access {
            object,
            property: Selector::Member(self.part, property),
            port: self.port,
        }
    }
}

impl Access {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.matches_access(other, types, out)))]
    pub(super) fn connect(self, other: Self, types: &TypeTable) -> Option<Flow<InventoryId>> {
        if self.object != other.object {
            return None;
        }
        let (read, write, source, target) = match (self.port, other.port) {
            (Port::Read(t), Port::Write(s)) => (self, other, s, t),
            (Port::Write(s), Port::Read(t)) => (other, self, s, t),
            _ => return None,
        };
        if read.property.overlaps(write.property, types) {
            Some(Flow { source, target })
        } else {
            None
        }
    }
}
