use crate::engine::types::ExprIdx;
use perry_mir::ArrayExtent;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum IndexBound {
    Dense,
    Length(ExprIdx),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl IndexBound {
    /// A `fill` has written every index below its counter.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        covers(admitted(out), counted(limit, fill)),
        warranted(admitted(out), counted(limit, fill), needs_property())))]
    pub(crate) fn of_counter(limit: Option<u32>, fill: bool) -> Option<Self> {
        match (limit, fill) {
            (_, true) => Some(Self::Dense),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == raises(written(bound, position), needs_property())))]
    pub(crate) fn needs_property(bound: Option<Self>, position: Option<u32>) -> bool {
        bound.is_none() && !ArrayExtent::Index(position).dense()
    }
}
