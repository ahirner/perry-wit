#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) struct InstanceId(pub(crate) u32);

pub(crate) type Register = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    Local(Register),
    Result,
    Exception(Option<Register>),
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

impl OriginId {
    /// The final two frame ids distinguish returned module allocations from local aliases.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.shared()))]
    pub(crate) fn shared(self) -> bool {
        (self.0.0 == 0 && self.0.1 != u32::MAX) || self.0.0 == u32::MAX - 1
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.forwarded()))]
    pub(crate) fn forwarded(self) -> bool {
        self.0.0 >= u32::MAX - 1
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns Self::module(group)))]
    pub(crate) fn module(group: usize) -> Self {
        Self((group as u32, u32::MAX))
    }
}
impl Slot {
    /// The last column belongs to module declarations. Its last entry holds undefined.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns Self::module_storage(id)))]
    pub(crate) fn module_storage(id: u32) -> Self {
        Self((id, u32::MAX))
    }
}

pub(crate) const UNDEFINED: Slot = Slot((u32::MAX, u32::MAX));
// Disjoint ranges for registers, capture cells, fulfillment and rejection.
// The final slots are reserved for the function's outputs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LOCAL_LIMIT: Register = 0x2000_0000;

impl InstanceId {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires r<LOCAL_LIMIT,returns self.at((LOCAL_LIMIT+r) as u32)))]
    pub(crate) fn binding(self, r: Register) -> Slot {
        self.local(LOCAL_LIMIT + r)
    }

    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.index()))]
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.at((u32::MAX-5) as u32)))]
    pub(crate) fn elements(self) -> Slot {
        Slot((self.0, u32::MAX - 5))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.at(i)))]
    pub(crate) fn local(self, i: Register) -> Slot {
        Slot((self.0, i))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.env())(place)))]
    pub(crate) fn resolve(self, place: Place) -> Slot {
        let n = match place {
            Place::Local(i) => return self.local(i),
            Place::Result => 2,
            Place::Exception(None) => 3,
            Place::Exception(Some(r)) => return self.local(r),
            Place::Outside => 4,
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
