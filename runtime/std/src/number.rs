//! Dynamic numeric helpers (`parseInt`, `Number.prototype.toString`).

use perry_rt_sys::number::parse_integer;

#[inline(always)]
fn digit_byte(d: u8) -> u8 {
    if d < 10 { b'0' + d } else { b'a' + (d - 10) }
}

pub(crate) fn text(value: f64) -> *mut u8 {
    crate::runtime::from_bytes(crate::runtime::number_format(value, &mut [0; 40]))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_number_inspect(value: f64) -> *mut u8 {
    if value.to_bits() == (-0.0f64).to_bits() {
        crate::runtime::from_static(perry_rt_sys::static_text!("-0"))
    } else {
        text(value)
    }
}

fn format_radix(value: f64, radix: u32) -> *mut u8 {
    const CONSECUTIVE: f64 = (1u64 << 53) as f64;
    let base = f64::from(radix);
    let magnitude = value.abs();
    let mut integer = libm::trunc(magnitude);
    let mut fraction = magnitude - integer;
    let mut precision = (0.5 * (magnitude.next_up() - magnitude)).max(f64::from_bits(1));
    let mut digits = arrayvec::ArrayVec::<u8, 1100>::new();
    while fraction >= precision {
        fraction *= base;
        precision *= base;
        let digit = fraction as u8;
        digits.push(digit);
        fraction -= f64::from(digit);
        let rounds_up = fraction > 0.5 || fraction == 0.5 && digit % 2 == 1;
        if rounds_up && fraction + precision > 1.0 {
            while digits
                .last()
                .is_some_and(|&last| u32::from(last) + 1 == radix)
            {
                digits.pop();
            }
            match digits.last_mut() {
                Some(last) => *last += 1,
                None => integer += 1.0,
            }
            break;
        }
    }
    let mut zeros = 0;
    while integer / base >= CONSECUTIVE {
        integer /= base;
        zeros += 1;
    }
    let rounded_unit = (integer >= CONSECUTIVE).then(|| {
        let unit = (integer as u64 % u64::from(radix)) as u8;
        integer = (integer - f64::from(unit)) / base;
        digit_byte(unit)
    });
    let mut text = crate::runtime::Buffer::new();
    text.extend_from_slice(perry_rt_sys::number::format_integer(
        integer as u64,
        value < 0.0,
        radix,
        &mut [0; 66],
    ));
    text.extend_from_slice(rounded_unit.as_slice());
    for _ in 0..zeros {
        text.push(b'0');
    }
    if !digits.is_empty() {
        text.push(b'.');
        digits
            .into_iter()
            .for_each(|digit| text.push(digit_byte(digit)));
    }
    // SAFETY: the buffer holds ASCII digits, a sign and a point.
    unsafe { text.into_string() }
}

/// `Number.prototype.toString` with the integer `radix` from 2 to 36 that `builtins.ts` checks.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_number_to_string_radix(value: f64, radix: f64) -> *mut u8 {
    if radix == 10.0 || !value.is_finite() || value == 0.0 {
        text(value)
    } else {
        format_radix(value, radix as u32)
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_parse_int(string: *mut u8, radix: f64) -> f64 {
    let text = unsafe { core::str::from_utf8_unchecked(perry_rt_sys::bytes(string)) };
    parse_integer(text, radix)
}
