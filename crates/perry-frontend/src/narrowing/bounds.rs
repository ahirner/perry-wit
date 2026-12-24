use perry_mir::{Range, dense_indices, join::Monotone};

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires key matches Range::Bounds(i) ==> i.lower <= i.upper,
    ensures out == raises(written(key), names_a_property())))]
pub(crate) fn needs_property(dense: bool, key: Range) -> bool {
    match key {
        Range::Unknown => !dense,
        Range::Bounds(indices) if !dense => !indices.is_subset_of(dense_indices()),
        _ => false,
    }
}
