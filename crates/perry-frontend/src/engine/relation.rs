use super::types::{Idx, InstanceId};

pub(crate) type Register = usize;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    Local(Register),
    Receiver,
    Result,
    Exception,
    Outside,
    Undefined,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Flow<T> {
    pub(crate) source: T,
    pub(crate) target: T,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) struct Slot(pub(crate) (u32, u32));

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) struct OriginId(pub(crate) (u32, u32));

#[derive(Clone, Copy)]
pub(crate) struct Binding {
    pub(crate) owner: InstanceId,
    pub(crate) size: usize,
}

// Boundary inputs, receiver, three exits and a list element observation.
pub(crate) const UNDEFINED: Slot = Slot((u32::MAX, u32::MAX));
pub(crate) const LOCAL_LIMIT: usize = u32::MAX as usize - 5;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slot {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.0==(owner.0,(u32::MAX-2) as u32)))]
    pub(crate) fn result(owner: InstanceId) -> Self {
        Self((owner.0, u32::MAX - 2))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.0==(owner.0,(u32::MAX-5) as u32)))]
    pub(crate) fn elements(owner: InstanceId) -> Self {
        Self((owner.0, u32::MAX - 5))
    }
}

impl Binding {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.valid(),ensures
        out == (self.env())(Place::Local(i))
    ))]
    pub(crate) fn local(self, i: Register) -> Option<Slot> {
        if i >= self.size {
            return None;
        }
        Some(Slot((self.owner.index() as u32, i as u32)))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.valid(),returns (self.env())(place)))]
    pub(crate) fn resolve(self, place: Place) -> Option<Slot> {
        let n = match place {
            Place::Local(i) => return self.local(i),
            Place::Receiver => 1,
            Place::Result => return Some(Slot::result(self.owner)),
            Place::Exception => 3,
            Place::Outside => 4,
            Place::Undefined => return Some(UNDEFINED),
        };
        Some(Slot((self.owner.index() as u32, u32::MAX - n)))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=> requires self.valid(),to.valid(),
        ensures out==edge(self.env(),to.env(),source,target),composes(self.env(),to.env(),source,target,out)))]
    pub(crate) fn compose(self, source: Place, to: Self, target: Place) -> Option<Flow<Slot>> {
        Some(Flow {
            source: self.resolve(source)?,
            target: to.resolve(target)?,
        })
    }
}
