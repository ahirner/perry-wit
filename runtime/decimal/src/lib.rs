#![no_std]

#[cfg(not(target_arch = "wasm32"))]
extern crate std;
use perry_rt_sys::{
    number::{DecimalSyntax, scan_decimal, split_sign},
    whitespace::trim_start_bytes,
};

/// ECMAScript `parseFloat(string)`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_parse_float(string: *mut u8) -> f64 {
    let trimmed = trim_start_bytes(unsafe { perry_rt_sys::bytes(string) });
    let (negative, rest) = split_sign(trimmed);
    if rest.starts_with(b"Infinity") {
        return if negative {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        };
    }
    let Ok(literal) = scan_decimal::<false>(rest, DecimalSyntax::Prefix) else {
        return f64::NAN;
    };
    literal.float(negative).unwrap_or(f64::NAN)
}

/// ECMAScript `StringToNumber` (`Number(string)`).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_string_to_number(string: *mut u8) -> f64 {
    perry_rt_sys::number::string_to_number(unsafe { perry_rt_sys::bytes(string) })
}
