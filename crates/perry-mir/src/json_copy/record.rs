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

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures covered(src@, dst@, tuple) ==> out.is_some(),
    out matches Some(v) ==> projection(src@, dst@, record, tuple, v@, src.len() as int)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant projection(src@, dst@, record, tuple, slots@, it.index@)))]
    for (i, field) in src.iter().enumerate() {
        let j = if tuple || i < dst.len() && field.0 == dst[i].0 {
            i
        } else {
            dst.iter().position(
                #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (other.0@ == field.0@)))]
                |other: &(String, T)| -> bool { other.0 == field.0 },
            )?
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
