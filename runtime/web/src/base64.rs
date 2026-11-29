//! HTML binary strings map each byte to one Unicode scalar in U+0000..=U+00FF.
use perry_rt_sys::{Buffer, bytes, layout::exception::INVALID_CHARACTER_ERROR};
const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn invalid() -> *mut u8 {
    perry_rt_sys::raise_static!(INVALID_CHARACTER_ERROR, "Invalid character");
    core::ptr::null_mut()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_btoa(value: *mut u8) -> *mut u8 {
    // SAFETY: the intrinsic receives a live Perry string with UTF-8 storage.
    let value = unsafe { core::str::from_utf8_unchecked(bytes(value)) };
    let mut output = Buffer::new();
    let mut pending = 0u32;
    let mut bits = 0u32;
    for ch in value.chars() {
        let Ok(byte) = u8::try_from(ch as u32) else {
            return invalid();
        };
        pending = (pending << 8) | u32::from(byte);
        bits += 8;
        while bits >= 6 {
            bits -= 6;
            output.push(ALPHABET[((pending >> bits) & 63) as usize]);
        }
    }
    if bits > 0 {
        output.push(ALPHABET[((pending << (6 - bits)) & 63) as usize]);
    }
    while !output.len().is_multiple_of(4) {
        output.push(b'=');
    }
    // SAFETY: the base64 alphabet and padding are ASCII.
    unsafe { output.into_string() }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_atob(value: *mut u8) -> *mut u8 {
    let mut output = Buffer::new();
    let mut pending = 0u32;
    let mut bits = 0u32;
    let mut digits = 0usize;
    let mut padding = 0usize;
    // SAFETY: the intrinsic receives a live Perry string.
    for &byte in unsafe { bytes(value) } {
        if byte.is_ascii_whitespace() {
            continue;
        }
        if byte == b'=' {
            padding += 1;
            if padding > 2 {
                return invalid();
            }
            continue;
        }
        if padding != 0 {
            return invalid();
        }
        digits += 1;
        let digit = match byte {
            b'A'..=b'Z' => byte - b'A',
            b'a'..=b'z' => byte - b'a' + 26,
            b'0'..=b'9' => byte - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return invalid(),
        };
        pending = (pending << 6) | u32::from(digit);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            let decoded = char::from((pending >> bits) as u8);
            output.extend_from_slice(decoded.encode_utf8(&mut [0u8; 4]).as_bytes());
        }
    }
    if digits % 4 == 1 || (padding != 0 && !(digits + padding).is_multiple_of(4)) {
        return invalid();
    }
    // SAFETY: each emitted byte value was encoded as a UTF-8 scalar.
    unsafe { output.into_string() }
}
