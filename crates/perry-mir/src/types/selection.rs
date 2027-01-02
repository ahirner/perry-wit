use super::TypeHandle;
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordField {
    pub index: usize,
    pub ty: TypeHandle,
}

/// Search in name order and return the physical slot, including for nominal layouts.
pub(super) fn lookup(
    slots: &[(String, TypeHandle)],
    by_name: Option<&[usize]>,
    compare: impl Fn(&str) -> Ordering,
) -> Option<RecordField> {
    let mut lo = 0;
    let mut hi = slots.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let index = match by_name {
            Some(indices) => *indices.get(mid)?,
            None => mid,
        };
        let (name, ty) = slots.get(index)?;
        match compare(name.as_str()) {
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return Some(RecordField { index, ty: *ty }),
        }
    }
    None
}
