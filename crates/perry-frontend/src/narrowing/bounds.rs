use perry_mir::{Interval, Range, dense_lengths};

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires key matches Range::Bounds(i) ==> i.lower <= i.upper,
    ensures out == raises(written(dense, key), outside_dense_storage())))]
pub(crate) fn needs_property(dense: bool, key: Range) -> bool {
    match key {
        Range::Unknown => !dense,
        Range::Bounds(Interval { lower, upper }) if !dense => {
            lower < 0 || upper >= dense_lengths().upper
        }
        _ => false,
    }
}
