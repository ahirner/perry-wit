use super::{
    Slot,
    property::{Part, Property, Provenance, Selector, Value},
};
use crate::engine::{
    relation::{Flow, InstanceId, OriginId, Register},
    types::TypeTable,
};

use perry_mir::site::Sequence;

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
pub(super) enum Edit<I> {
    Data(Port<I>),
    ReflectGet(I),
    ReflectSet(I, I),
    Has(I),
    Delete(I, I),
    Sequence(Sequence, I),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<I: Copy> Edit<I> {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.sequence()))]
    pub(super) fn sequence(self) -> Option<Sequence> {
        match self {
            Self::Sequence(step, _) => Some(step),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.part()))]
    pub(super) fn part(self) -> Part {
        match self {
            Self::Sequence(Sequence::Hole, _) | Self::Delete(..) => Part::Absent,
            Self::Has(_) => Part::Presence,
            _ => Part::Data,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.port()))]
    pub(super) fn port(self) -> Port<I> {
        match self {
            Self::Data(p) => p,
            Self::ReflectGet(r) | Self::Has(r) => Port::Read(r),
            Self::Sequence(Sequence::Iterate | Sequence::Each(_), r) => Port::Read(r),
            Self::Sequence(_, w) | Self::Delete(w, _) | Self::ReflectSet(w, _) => Port::Write(w),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.status()))]
    pub(super) fn status(self) -> Option<I> {
        match self {
            Self::Delete(_, r) | Self::ReflectSet(_, r) => Some(r),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(super) struct Member<I = Register, K = Key<I>> {
    pub(super) base: I,
    pub(super) receiver: I,
    pub(super) key: K,
    pub(super) edit: Edit<I>,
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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(out => ensures self.faithful(frame,out),self.resolves(frame,out),out==self.bind(frame)))]
    pub(super) fn bind(self, frame: InstanceId) -> Reference {
        Reference {
            base: frame.local(self.base),
            receiver: frame.local(self.receiver),
            key: match self.key {
                Key::Fixed(k) => Key::Fixed(k),
                Key::Capture(id) => Key::Capture(id),
                Key::Computed(i) => Key::Computed(frame.local(i)),
            },
            edit: match self.edit {
                Edit::Data(Port::Read(r)) => Edit::Data(Port::Read(frame.local(r))),
                Edit::Data(Port::Write(w)) => Edit::Data(Port::Write(frame.local(w))),
                Edit::ReflectGet(r) => Edit::ReflectGet(frame.local(r)),
                Edit::Has(r) => Edit::Has(frame.local(r)),
                Edit::ReflectSet(w, r) => Edit::ReflectSet(frame.local(w), frame.local(r)),
                Edit::Delete(w, r) => Edit::Delete(frame.local(w), frame.local(r)),
                Edit::Sequence(step, w) => Edit::Sequence(step, frame.local(w)),
            },
        }
    }
}

impl<I: Copy, K> Member<I, K> {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.storage()))]
    pub(super) fn storage(self) -> I {
        match self.edit.port() {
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
