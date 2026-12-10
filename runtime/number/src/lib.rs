#![no_std]

#[cfg(not(target_arch = "wasm32"))]
extern crate std;

use perry_rt_sys as _;
/// Writes the ECMAScript representation into the caller's forty-byte buffer.
///
/// # Safety
/// `output` must point to at least forty writable bytes.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn number_format(value: f64, output: *mut u8) -> u32 {
    // Every i32 has an exact, non-exponential ECMAScript decimal representation.
    let integer = value as i32;
    let mut digits = [0u8; 66];
    let mut buffer = ryu_js::Buffer::new();
    let text = if f64::from(integer) == value {
        perry_rt_sys::number::format_integer(
            u64::from(integer.unsigned_abs()),
            integer < 0,
            10,
            &mut digits,
        )
    } else {
        buffer.format(value).as_bytes()
    };
    // SAFETY: both representations fit in the caller's forty-byte buffer.
    unsafe {
        core::ptr::copy_nonoverlapping(text.as_ptr(), output, text.len());
    }
    text.len() as u32
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn number_exception_display(exception: *mut u8) -> *mut u8 {
    perry_rt_sys::exception_display::<true>(exception)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn integer_exception_display(exception: *mut u8) -> *mut u8 {
    perry_rt_sys::exception_display::<false>(exception)
}

/// `Number.prototype.toFixed`: `value` with `digits` fraction digits, or null after raising a
/// `RangeError` when `digits` is not between 0 and 100.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn number_to_fixed(value: f64, digits: f64) -> *mut u8 {
    let Some(digits) = u8::try_from(perry_rt_sys::number::integer(digits))
        .ok()
        .filter(|&digits| digits <= 100)
    else {
        perry_rt_sys::raise_static!(
            perry_rt_sys::RANGE_ERROR,
            "toFixed() digits argument must be between 0 and 100"
        );
        return core::ptr::null_mut();
    };
    let (mut fixed, mut buffer) = (
        [0; perry_rt_sys::number::FIXED_CAPACITY],
        ryu_js::Buffer::new(),
    );
    // From 1e21 on, and for NaN and infinities, the result is the number's string.
    let text = if value.abs() < 1e21 {
        perry_rt_sys::number::to_fixed(value, digits, &mut fixed)
    } else {
        buffer.format(value).as_bytes()
    };
    perry_rt_sys::from_bytes(text)
}

#[cfg(test)]
mod tests {
    #[test]
    fn integer_fast_path_matches_ecmascript_formatter() {
        let mut expected = ryu_js::Buffer::new();
        let mut output = [0; 40];
        let mut check = |value| {
            // SAFETY: output holds the forty bytes required by number_format.
            let len = unsafe { super::number_format(value, output.as_mut_ptr()) } as usize;
            assert_eq!(
                &output[..len],
                expected.format(value).as_bytes(),
                "{value:?}"
            );
        };
        for integer in i16::MIN..=i16::MAX {
            check(f64::from(integer));
        }
        for value in [
            -0.0,
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::from(i32::MIN),
            f64::from(i32::MAX),
            1e-6,
            1e-7,
            1e20,
            1e21,
        ] {
            check(value);
            if value.is_finite() {
                check(value.next_up());
                check(value.next_down());
            }
        }
        let mut bits = 7u64;
        for _ in 0..10_000 {
            bits = bits.wrapping_mul(6364136223846793005).wrapping_add(1);
            check(f64::from(bits as i32));
            check(f64::from_bits(bits));
        }
    }
}
