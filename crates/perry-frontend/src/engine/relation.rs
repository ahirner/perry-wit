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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) struct Slot(pub(crate) (u32, u32));

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(crate) struct OriginId(pub(crate) (u32, u32));

impl OriginId {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.shared()))]
    pub(crate) fn shared(self) -> bool {
        (self.0.0 == 0 && self.0.1 != u32::MAX)
            || self.0.0 >= GLOBAL
            || (self.0.0 < FORMAL && INPUT_BASE <= self.0.1 && self.0.1 < u32::MAX - LOCAL_LIMIT)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns Self::module(group)))]
    pub(crate) fn module(group: usize) -> Self {
        Self((group as u32, u32::MAX))
    }
}
pub(crate) const UNDEFINED: Slot = Slot((u32::MAX, u32::MAX));
// Disjoint ranges for registers, capture cells, fulfillment and rejection.
// The final slots are reserved for the function's outputs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LOCAL_LIMIT: Register = 0x2000_0000;
/// Adapter parameter origins sit between allocation sites and async call results.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const INPUT_BASE: Register = u32::MAX - 2 * LOCAL_LIMIT;

/// The first word identifies an actor, a formal of that actor, or a call site
/// returning a local or module object. The second word is its relative position.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FORMAL: u32 = 0x4000_0000;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const RETURNED: u32 = 2 * FORMAL;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const GLOBAL: u32 = 3 * FORMAL;

impl InstanceId {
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

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.address(place)))]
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
}
