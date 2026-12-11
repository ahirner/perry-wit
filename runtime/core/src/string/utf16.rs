use super::{Str, from_static, new};
use crate::region::perry_alloc;
use core::{ptr, slice};

#[unsafe(no_mangle)]
pub(super) extern "C" fn perry_string_surrogate(unit: f64) -> *mut u8 {
    let string = from_static(perry_abi::static_text!("�")).cast::<Str>();
    let unit = unit as u16;
    unsafe {
        if unit < 0xdc00 {
            (*string).trailing_high = unit
        } else {
            (*string).leading_low = unit
        }
    }
    string.cast()
}

/// Both operands are nonempty. Only their adjoining ends can form a new scalar.
pub(super) unsafe fn concat(left: &Str, right: &Str) -> *mut u8 {
    let joined = left.trailing_high != 0 && right.leading_low != 0;
    let trim = if joined { 3 } else { 0 };
    let len = crate::sequence_length(left.len, right.len) - 2 * u32::from(joined);
    let data = perry_alloc(len);
    unsafe {
        let prefix = (left.len - trim) as usize;
        ptr::copy_nonoverlapping(left.data, data, prefix);
        let mut tail = data.add(prefix);
        if joined {
            let code = 0x10000
                + (u32::from(left.trailing_high - 0xd800) << 10)
                + u32::from(right.leading_low - 0xdc00);
            char::from_u32_unchecked(code).encode_utf8(slice::from_raw_parts_mut(tail, 4));
            tail = tail.add(4);
        }
        ptr::copy_nonoverlapping(
            right.data.add(trim as usize),
            tail,
            (right.len - trim) as usize,
        );
        let string = new(
            len,
            left.scalars + right.scalars - u32::from(joined),
            data,
            ptr::null_mut(),
        )
        .cast::<Str>();
        (*string).leading_low = left.leading_low;
        (*string).trailing_high = right.trailing_high;
        string.cast()
    }
}
