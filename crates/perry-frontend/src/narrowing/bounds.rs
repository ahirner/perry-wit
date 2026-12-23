use crate::engine::types::ExprIdx;
use perry_mir::ArrayExtent;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum IndexBound {
    Dense,
    Length(ExprIdx),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Counter {
    /// Can be negative or fractional, and then names no index.
    Number,
    Index,
    /// An index below which every element has been written.
    Fill,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl IndexBound {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        covers(admitted(out), counted(counter, limit)),
        warranted(admitted(out), counted(counter, limit), needs_property())))]
    pub(crate) fn of_counter(counter: Counter, limit: Option<u32>) -> Option<Self> {
        match (counter, limit) {
            (Counter::Fill, _) => Some(Self::Dense),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures covers(admitted(out), counted(counter, limit))))]
    pub(crate) fn of_items(counter: Counter, limit: Option<u32>) -> Option<Self> {
        match (counter, ArrayExtent::Length(limit).dense()) {
            (_, true) => Some(Self::Dense),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == raises(written(bound, position), needs_property())))]
    pub(crate) fn needs_property(bound: Option<Self>, position: Option<u32>) -> bool {
        bound.is_none() && !ArrayExtent::Index(position).dense()
    }
}
