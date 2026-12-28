use super::{Idx, InstanceId, InvocationId};
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Reader {
    Body(InstanceId),
    Callback(InvocationId),
}

impl Reader {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.index()))]
    pub(super) fn index(self) -> usize {
        match self {
            Self::Body(id) => 2 * id.index(),
            Self::Callback(id) => 2 * id.index() + 1,
        }
    }
}

/// Dynamic values and writes that can change the protocol used by reflective reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum DynamicSource {
    CallableProperty,
    PrototypeConversion,
    DynamicIterable,
    BoxedCall,
    DynamicArray,
    DynamicElementWrite,
    SparseArrays,
    ReconfiguredArray,
    ReachedPrototype,
}

impl DynamicSource {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.index()))]
    pub(super) fn index(self) -> usize {
        self as usize
    }
}

pub(super) const CONVERSION_KEYS: [&str; 3] = ["toString", "valueOf", "__proto__"];

pub(super) fn conversion_key(name: &str) -> bool {
    CONVERSION_KEYS.contains(&name)
}
