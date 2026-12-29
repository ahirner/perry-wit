use super::{
    Slot,
    property::{Part, Property, Provenance, Selector, Value},
};
use crate::engine::{
    relation::OriginId,
    relation::{Flow, Register},
    types::InstanceId,
    types::TypeTable,
};

pub(super) type Reference = Member<Slot>;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) enum Key<I = Slot> {
    Fixed(Property),
    Capture(super::LocalIdx),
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
    pub(super) port: Port<Slot>,
}

impl Member {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.resolves(frame,out)))]
    pub(super) fn bind(self, frame: InstanceId) -> Reference {
        Reference {
            base: frame.local(self.base),
            receiver: frame.local(self.receiver),
            key: match self.key {
                Key::Fixed(k) => Key::Fixed(k),
                Key::Capture(id) => Key::Capture(id),
                Key::Computed(i) => Key::Computed(frame.local(i)),
            },
            part: self.part,
            port: match self.port {
                Port::Read(r) => Port::Read(frame.local(r)),
                Port::Write(w) => Port::Write(frame.local(w)),
            },
        }
    }
}

impl Reference {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.owner()))]
    pub(super) fn storage(self) -> Slot {
        match self.port {
            Port::Read(_) => self.base,
            Port::Write(_) => self.receiver,
        }
    }
}
impl Access {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.matches_access(other, types, out)))]
    pub(super) fn connect(self, other: Self, types: &TypeTable) -> Option<Flow<Slot>> {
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

impl Value {
    #[cfg_attr(verus_keep_ghost,verus_spec(returns identity(self)))]
    pub(super) fn identity(self) -> Option<Object> {
        match self.origin {
            Provenance::Object(id) => Some(Object::Local(id)),
            Provenance::Open => Some(Object::Exposed),
            _ => None,
        }
    }
}
