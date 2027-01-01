use crate::{Interval, Range, dense_indices, join::Monotone};

#[cfg_attr(
    not(verus_keep_ghost),
    pliron::derive::pliron_attr(name = "perry.array_keys", format, verifier = "succ")
)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Debug, Hash)]
pub enum ArrayKeys {
    Elements,
    Indices,
    Numbers,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ArrayKeys {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out is Elements ==> all(keys, |i: int| 0 <= i && stored(i + 1)),
        !(out is Numbers) ==> all(keys, |i: int| 0 <= i < u32::MAX)))]
    pub fn within(keys: Range) -> Self {
        let indices = Interval {
            lower: 0,
            upper: u32::MAX as i128 - 1,
        };
        match keys {
            Range::Bottom => Self::Elements,
            Range::Bounds(keys) if keys.is_subset_of(dense_indices()) => Self::Elements,
            Range::Bounds(keys) if keys.is_subset_of(indices) => Self::Indices,
            _ => Self::Numbers,
        }
    }
}
