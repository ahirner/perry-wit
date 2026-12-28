use super::{
    InventoryId,
    property::{Part, Property, Selector},
};
use crate::engine::{
    relation::{Binding, Flow, Register},
    types::{OriginId, TypeTable},
};

pub(super) type Reference = Member<InventoryId>;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Key<I = InventoryId> {
    Fixed(Property),
    Computed(I),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Port<I> {
    Read(I),
    Write(I),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) struct Member<I = Register> {
    pub(super) base: I,
    pub(super) receiver: I,
    pub(super) key: Key<I>,
    pub(super) part: Part,
    pub(super) port: Port<I>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Object {
    Local(OriginId),
    Exposed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) struct Access {
    pub(super) object: Object,
    pub(super) property: Selector,
    pub(super) port: Port<InventoryId>,
}

impl Member {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.resolves(frame.places@,out)))]
    pub(super) fn bind(self, frame: &Binding<'_, InventoryId>) -> Option<Reference> {
        let reg = frame.places;
        Some(Reference {
            base: *reg.get(self.base)?,
            receiver: *reg.get(self.receiver)?,
            key: match self.key {
                Key::Fixed(k) => Key::Fixed(k),
                Key::Computed(i) => Key::Computed(*reg.get(i)?),
            },
            part: self.part,
            port: match self.port {
                Port::Read(r) => Port::Read(*reg.get(r)?),
                Port::Write(w) => Port::Write(*reg.get(w)?),
            },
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
