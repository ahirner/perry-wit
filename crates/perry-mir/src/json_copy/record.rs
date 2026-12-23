#[derive(Clone, Copy)]
pub struct Slot<P: Copy, R: Copy> {
    pub types: P,
    pub field: Option<(R, usize)>,
}

pub(super) type Transfer<T, R> = Slot<(T, T), R>;

impl<T: Copy, R: Copy> Transfer<T, R> {
    pub(super) fn payload(source: T, target: T) -> Self {
        Self {
            types: (source, target),
            field: None,
        }
    }
}

pub(super) fn project<T: Copy, R: Copy>(
    src: &[(String, T)],
    dst: &[(String, T)],
    record: R,
    tuple: bool,
) -> Option<Vec<Option<Transfer<T, R>>>> {
    if tuple && src.len() != dst.len() {
        return None;
    }
    let mut slots = vec![None; dst.len()];
    for (i, field) in src.iter().enumerate() {
        let j = if tuple || i < dst.len() && field.0 == dst[i].0 {
            i
        } else {
            dst.iter()
                .position(|other: &(String, T)| -> bool { other.0 == field.0 })?
        };
        if slots[j].is_some() {
            return None;
        }
        slots[j] = Some(Slot {
            types: (field.1, dst[j].1),
            field: Some((record, i)),
        });
    }
    Some(slots)
}
