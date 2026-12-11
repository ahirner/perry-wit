use super::{Str, header, new};
use crate::layout::string::{UNPAIRED, Unpaired};
use crate::region::perry_alloc;
use core::{mem::size_of, ptr, slice};

const REPLACEMENT: &[u8] = "\u{fffd}".as_bytes();

/// The byte projection is always valid UTF-8, including for canonical ABI transfers.
unsafe fn allocate(len: u32, scalars: u32, count: u32) -> (*mut Str, *mut Unpaired) {
    if count == 0 {
        return (
            new(len, scalars, perry_alloc(len), ptr::null_mut()).cast(),
            ptr::null_mut(),
        );
    }
    let offset = crate::byte_size(count, size_of::<Unpaired>() as u32, 4);
    let owner = perry_alloc(crate::sequence_length(offset, len));
    unsafe {
        owner.cast::<u32>().write(count);
        let string = header();
        string.write(Str::new(
            owner.add(offset as usize),
            len,
            scalars,
            ptr::null_mut(),
            owner,
            offset,
        ));
        (*string).flags = UNPAIRED;
        (string, owner.add(4).cast())
    }
}

#[unsafe(no_mangle)]
pub(super) extern "C" fn perry_string_surrogate(unit: f64) -> *mut u8 {
    unsafe {
        let (string, entry) = allocate(REPLACEMENT.len() as u32, 1, 1);
        ptr::copy_nonoverlapping(REPLACEMENT.as_ptr(), (*string).data, REPLACEMENT.len());
        entry.write(Unpaired {
            offset: (*string).offset,
            unit: unit as u16,
        });
        string.cast()
    }
}

pub(super) unsafe fn concat(left: &Str, right: &Str) -> *mut u8 {
    unsafe {
        let (mut front, mut back) = (left.unpaired(), right.unpaired());
        let pair = front.last().zip(back.first()).and_then(|(high, low)| {
            (high.offset + 3 == left.offset + left.len
                && low.offset == right.offset
                && high.unit <= 0xdbff
                && low.unit >= 0xdc00)
                .then(|| {
                    0x10000 + (u32::from(high.unit) - 0xd800) * 1024 + u32::from(low.unit) - 0xdc00
                })
        });
        let len = crate::sequence_length(left.len, right.len) - 2 * u32::from(pair.is_some());
        let scalars = left.scalars + right.scalars - u32::from(pair.is_some());
        let count = front.len() + back.len() - 2 * usize::from(pair.is_some());
        let (string, mut entries) = allocate(len, scalars, count as u32);
        let dst = (*string).data;
        if let Some(point) = pair {
            let prefix = left.len as usize - 3;
            ptr::copy_nonoverlapping(left.data, dst, prefix);
            char::from_u32_unchecked(point)
                .encode_utf8(slice::from_raw_parts_mut(dst.add(prefix), 4));
            ptr::copy_nonoverlapping(
                right.data.add(3),
                dst.add(prefix + 4),
                right.len as usize - 3,
            );
            front = &front[..front.len() - 1];
            back = &back[1..];
        } else {
            ptr::copy_nonoverlapping(left.data, dst, left.len as usize);
            ptr::copy_nonoverlapping(right.data, dst.add(left.len as usize), right.len as usize);
        }
        for (items, source, skip, written) in [
            (front, left, 0, 0),
            (back, right, 2 * u32::from(pair.is_some()), left.len),
        ] {
            for entry in items {
                let relative = entry.offset - source.offset - skip;
                entries.write(Unpaired {
                    offset: (*string).offset + written + relative,
                    unit: entry.unit,
                });
                entries = entries.add(1);
            }
        }
        string.cast()
    }
}
