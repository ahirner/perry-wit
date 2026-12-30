use super::{RecordType, TypePair};
use pliron::r#type::{TypeHandle, TypedHandle};

#[derive(Clone, Copy)]
pub struct CopySlot {
    pub types: TypePair,
    pub field: Option<(TypedHandle<RecordType>, usize)>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(slots) ==> copied(src@, dst@, record, tuple, slots@, src.len() as int)))]
pub(super) fn project(
    src: &[(String, TypeHandle)],
    dst: &[(String, TypeHandle)],
    record: TypedHandle<RecordType>,
    tuple: bool,
) -> Option<Vec<Option<CopySlot>>> {
    if tuple && src.len() != dst.len() {
        return None;
    }
    let mut slots = vec![None; dst.len()];
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant copied(src@, dst@, record, tuple, slots@, it.index@ as int)))]
    for (i, field) in src.iter().enumerate() {
        let j = if tuple || i < dst.len() && field.0 == dst[i].0 {
            i
        } else {
            dst.iter()
                .position(
                    #[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (other.0@ == field.0@)))]
                    |other: &(String, TypeHandle)| -> bool { other.0 == field.0 })?
        };
        if slots[j].is_some() {
            return None;
        }
        slots[j] = Some(CopySlot {
            types: (field.1, dst[j].1),
            field: Some((record, i)),
        });
    }
    Some(slots)
}
