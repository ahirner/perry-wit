//! HTML binary strings and Uint8Array share the same base64 alphabet and chunk codec.
use crate::{Buffer, TYPE_ERROR, bytes, bytes_view, view_bytes};
use perry_rt_sys::{
    Bytes,
    layout::{
        exception::{INVALID_CHARACTER_ERROR, SYNTAX_ERROR},
        record,
    },
};

const STANDARD: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
const URL_SAFE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

#[derive(Clone, Copy, PartialEq)]
enum Tail {
    Loose,
    Strict,
    Stop,
}

fn alphabet(option: *mut u8) -> Option<&'static [u8; 64]> {
    match unsafe { bytes(option) } {
        b"base64" => Some(STANDARD),
        b"base64url" => Some(URL_SAFE),
        _ => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid base64 alphabet");
            None
        }
    }
}

fn options(alphabet_name: *mut u8, tail: *mut u8) -> Option<(&'static [u8; 64], Tail)> {
    let alphabet = alphabet(alphabet_name)?;
    let tail = match unsafe { bytes(tail) } {
        b"loose" => Tail::Loose,
        b"strict" => Tail::Strict,
        b"stop-before-partial" => Tail::Stop,
        _ => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid lastChunkHandling");
            return None;
        }
    };
    Some((alphabet, tail))
}

fn encode(input: impl Iterator<Item = u8>, alphabet: &[u8; 64], omit_padding: bool) -> *mut u8 {
    let mut output = Buffer::new();
    let mut pending = 0u32;
    let mut bits = 0;
    for byte in input {
        pending = (pending << 8) | u32::from(byte);
        bits += 8;
        while bits >= 6 {
            bits -= 6;
            output.push(alphabet[((pending >> bits) & 63) as usize]);
        }
    }
    if bits > 0 {
        output.push(alphabet[((pending << (6 - bits)) & 63) as usize]);
    }
    if !omit_padding {
        while !output.len().is_multiple_of(4) {
            output.push(b'=');
        }
    }
    // SAFETY: both alphabets and the padding are ASCII.
    unsafe { output.into_string() }
}

// Only publish complete chunks. A short destination can leave an entire quartet unread.
fn decode(
    input: &[u8],
    alphabet: &[u8; 64],
    tail: Tail,
    capacity: usize,
    mut emit: impl FnMut(&[u8]),
) -> Result<(usize, usize), ()> {
    let mut digits = input
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, byte)| !byte.is_ascii_whitespace());
    let (mut read, mut written) = (0, 0);
    let (mut chunk, mut n) = (0u32, 0);
    while written < capacity {
        let digit = match digits.next() {
            Some((index, byte)) if byte != b'=' => {
                let digit = match byte {
                    b'A'..=b'Z' => byte - b'A',
                    b'a'..=b'z' => byte - b'a' + 26,
                    b'0'..=b'9' => byte - b'0' + 52,
                    _ if byte == alphabet[62] => 62,
                    _ if byte == alphabet[63] => 63,
                    _ => return Err(()),
                };
                if n > capacity - written {
                    break;
                }
                if n == 3 {
                    read = index + 1;
                }
                digit
            }
            end => {
                if end.is_none() {
                    if n == 0 {
                        return Ok((input.len(), written));
                    }
                    if tail == Tail::Stop {
                        break;
                    }
                    if tail == Tail::Strict {
                        return Err(());
                    }
                } else {
                    if n == 2 {
                        match digits.next() {
                            Some((_, b'=')) => {}
                            None if tail == Tail::Stop => break,
                            _ => return Err(()),
                        }
                    }
                    if digits.next().is_some() {
                        return Err(());
                    }
                }
                if n < 2 || (tail == Tail::Strict && chunk & ((1 << (8 - 2 * n)) - 1) != 0) {
                    return Err(());
                }
                let decoded = (chunk << (6 * (4 - n))).to_be_bytes();
                emit(&decoded[1..n]);
                return Ok((input.len(), written + n - 1));
            }
        };
        chunk = (chunk << 6) | u32::from(digit);
        n += 1;
        if n == 4 {
            emit(&chunk.to_be_bytes()[1..]);
            written += 3;
            chunk = 0;
            n = 0;
        }
    }
    Ok((read, written))
}

fn invalid_character() -> *mut u8 {
    perry_rt_sys::raise_static!(INVALID_CHARACTER_ERROR, "Invalid character");
    core::ptr::null_mut()
}

fn syntax_error() {
    perry_rt_sys::raise_static!(SYNTAX_ERROR, "Invalid base64 string");
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_btoa(value: *mut u8) -> *mut u8 {
    let text = unsafe { core::str::from_utf8_unchecked(bytes(value)) };
    if text.chars().any(|ch| ch > '\u{ff}') {
        return invalid_character();
    }
    encode(text.chars().map(|ch| ch as u8), STANDARD, false)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_atob(value: *mut u8) -> *mut u8 {
    let mut output = Buffer::new();
    if decode(
        unsafe { bytes(value) },
        STANDARD,
        Tail::Loose,
        usize::MAX,
        |chunk| {
            for &byte in chunk {
                output.extend_from_slice(char::from(byte).encode_utf8(&mut [0; 2]).as_bytes());
            }
        },
    )
    .is_err()
    {
        return invalid_character();
    }
    // SAFETY: each byte was encoded as a UTF-8 scalar.
    unsafe { output.into_string() }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_bytes_to_base64(
    view: *mut u8,
    name: *mut u8,
    omit_padding: u32,
) -> *mut u8 {
    let Some(alphabet) = alphabet(name) else {
        return core::ptr::null_mut();
    };
    if unsafe { Bytes::attached_view(view) }.is_none() {
        return core::ptr::null_mut();
    }
    encode(
        unsafe { view_bytes(view) }.iter().copied(),
        alphabet,
        omit_padding != 0,
    )
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_bytes_from_base64(
    text: *mut u8,
    name: *mut u8,
    tail: *mut u8,
) -> *mut u8 {
    let Some((alphabet, tail)) = options(name, tail) else {
        return core::ptr::null_mut();
    };
    let mut output = Buffer::new();
    match decode(
        unsafe { bytes(text) },
        alphabet,
        tail,
        usize::MAX,
        |chunk| output.extend_from_slice(chunk),
    ) {
        Ok((_, len)) => bytes_view(len as u32, output.as_mut_slice().as_mut_ptr()),
        Err(()) => {
            syntax_error();
            core::ptr::null_mut()
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_bytes_set_from_base64(
    view: *mut u8,
    text: *mut u8,
    name: *mut u8,
    tail: *mut u8,
    counts: *mut u8,
) {
    let Some((alphabet, tail)) = options(name, tail) else {
        return;
    };
    let Some(view) = (unsafe { Bytes::attached_view(view) }) else {
        return;
    };
    let mut dest = view.data;
    match decode(
        unsafe { bytes(text) },
        alphabet,
        tail,
        view.len as usize,
        |chunk| {
            // SAFETY: decode bounds each write by the remaining space in this view.
            unsafe {
                core::ptr::copy_nonoverlapping(chunk.as_ptr(), dest, chunk.len());
                dest = dest.add(chunk.len());
            }
        },
    ) {
        Ok((read, written)) => unsafe {
            // The compiler supplies a two-number record in read, written order.
            counts
                .add(record::field(0) as usize)
                .cast::<f64>()
                .write_unaligned(read as f64);
            counts
                .add(record::field(1) as usize)
                .cast::<f64>()
                .write_unaligned(written as f64);
        },
        Err(()) => syntax_error(),
    }
}
