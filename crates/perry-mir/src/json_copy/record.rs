use super::{RecordType, TypePair};
use pliron::r#type::{TypeHandle, TypedHandle};

#[derive(Clone, Copy)]
pub struct CopySlot {
    pub types: TypePair,
    pub field: Option<(TypedHandle<RecordType>, usize)>,
}

/// The source of each target field, matched by name, or by position in a tuple.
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
    for (i, field) in src.iter().enumerate() {
        let j = if tuple || i < dst.len() && field.0 == dst[i].0 {
            i
        } else {
            dst.iter()
                .position(|other: &(String, TypeHandle)| -> bool { other.0 == field.0 })?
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
