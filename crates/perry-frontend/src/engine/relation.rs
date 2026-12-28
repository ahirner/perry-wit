use super::types::{Idx, InstanceId};

pub(crate) type Register = usize;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Action {
    Assign(Register, Register),
    Read(Register, Register),
    Write(Register, Register),
    Return(Register),
    Throw(Register),
    Escape(Register),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    Local(Register),
    Receiver,
    Result,
    Exception,
    Outside,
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

// One column for boundary inputs and one for each of the four distinguished places.
pub(crate) const LOCAL_LIMIT: usize = u32::MAX as usize - 4;

impl Action {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures summarizes(self, out)))]
    pub(crate) fn summarize(self) -> Flow<Place> {
        use Place::*;
        let (source, target) = match self {
            Self::Assign(x, y) | Self::Read(x, y) | Self::Write(x, y) => (y, Local(x)),
            Self::Return(x) => (x, Result),
            Self::Throw(x) => (x, Exception),
            Self::Escape(x) => (x, Outside),
        };
        Flow {
            source: Local(source),
            target,
        }
    }
}

impl Binding {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.valid(),ensures
        out == self.env().lookup(Place::Local(i))
    ))]
    pub(crate) fn local(self, i: Register) -> Option<Slot> {
        if i >= self.size {
            return None;
        }
        Some(Slot((self.owner.index() as u32, i as u32)))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.valid(),returns self.env().lookup(place)))]
    pub(crate) fn resolve(self, place: Place) -> Option<Slot> {
        let n = match place {
            Place::Local(i) => return self.local(i),
            Place::Receiver => 1,
            Place::Result => 2,
            Place::Exception => 3,
            Place::Outside => 4,
        };
        Some(Slot((self.owner.index() as u32, u32::MAX - n)))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(), ensures bound(self.env(), flow, out),composes(self.env(),flow,out)))]
    pub(crate) fn compose(self, flow: Flow<Place>) -> Option<Flow<Slot>> {
        Some(Flow {
            source: self.resolve(flow.source)?,
            target: self.resolve(flow.target)?,
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(), ensures evaluates(self.env(), action, out)))]
    pub(crate) fn apply_summary(self, action: Action) -> Option<Flow<Slot>> {
        self.compose(action.summarize())
    }
}
