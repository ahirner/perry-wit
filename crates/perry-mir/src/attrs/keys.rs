use crate::{Interval, Range, dense_indices, join::Monotone};

#[pliron::derive::pliron_attr(name = "perry.array_keys", format, verifier = "succ")]
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Debug, Hash)]
pub enum ArrayKeys {
    Elements,
    Indices,
    Numbers,
}

impl ArrayKeys {
    pub(crate) fn within(keys: Range) -> Self {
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
