use crate::engine::types::ExprIdx;
use perry_mir::{ArrayExtent, Interval, Range};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum IndexBound {
    Dense,
    Length(ExprIdx),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl IndexBound {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires key matches Range::Bounds(i) ==> i.lower <= i.upper,
        ensures out == raises(written(bound, key), needs_property())))]
    pub(crate) fn needs_property(bound: Option<Self>, key: Range) -> bool {
        match (bound, key) {
            (Some(_), _) | (_, Range::Bottom) => false,
            (_, Range::Unknown) => true,
            (_, Range::Bounds(Interval { lower, upper })) => {
                let last = if upper < u32::MAX as i128 {
                    Some(upper as u32)
                } else {
                    None
                };
                lower < 0 || !ArrayExtent::Index(last).dense()
            }
        }
    }
}
