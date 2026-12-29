use super::{
    Integer,
    demand::Demand,
    state::{Fact, Range},
};
use crate::binary::BinaryKind;

/// A declared integer instruction already wraps. This decision applies to operations on Number.
#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures admissible(kind,usage,inputs,exact,candidate,out)))]
pub(super) fn specialize(
    kind: BinaryKind,
    usage: Demand,
    inputs: [Range; 2],
    exact: Range,
    candidate: Integer,
    previous: Fact,
    expanded: bool,
) -> Option<Integer> {
    if !matches!(usage, Demand::Observed(_)) {
        return Some(candidate);
    }
    let Range::Bounds(bounds) = exact else {
        return None;
    };
    if matches!(kind, BinaryKind::Mul)
        && matches!(inputs,[Range::Bounds(a),Range::Bounds(b)]
            if (a.lower < 0 && b.lower <= 0 && b.upper >= 0)
                || (b.lower < 0 && a.lower <= 0 && a.upper >= 0))
    {
        return None;
    }
    let width = bounds.include(candidate)?;
    if width == candidate || previous == Fact::Integer(width) || !expanded {
        Some(width)
    } else {
        None
    }
}
