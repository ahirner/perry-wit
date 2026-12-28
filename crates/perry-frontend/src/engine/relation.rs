use super::types::InstanceId;

pub(crate) type Register = u32;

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

// Boundary inputs, receiver, three exits and a list element observation.
pub(crate) const UNDEFINED: Slot = Slot((u32::MAX, u32::MAX));
pub(crate) const LOCAL_LIMIT: Register = u32::MAX - 5;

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

impl InstanceId {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.at(i)))]
    pub(crate) fn local(self, i: Register) -> Slot {
        Slot((self.0, i))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.env())(place)))]
    pub(crate) fn resolve(self, place: Place) -> Slot {
        let n = match place {
            Place::Local(i) => return self.local(i),
            Place::Receiver => 1,
            Place::Result => return Slot::result(self),
            Place::Exception => 3,
            Place::Outside => 4,
            Place::Undefined => return UNDEFINED,
        };
        Slot((self.0, u32::MAX - n))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==edge(self.env(),to.env(),source,target),
        composes(self.env(),to.env(),source,target,out)))]
    pub(crate) fn compose(self, source: Place, to: Self, target: Place) -> Flow<Slot> {
        Flow {
            source: self.resolve(source),
            target: to.resolve(target),
        }
    }
}
