//! Checked adapter from owned guest byte ranges to the safe JSON codec.
//!
//! Results pack an error code in the high word and a value/offset in the low word.
//! Codes: 0 success, 1 syntax, 2 surrogate, 3 depth, 4 capacity, 6 memory range/overlap,
//! 7 malformed UTF-8.

use crate::{Error, parse::measure};
use core::str;

use memory::GuestRange;
use perry_rt_sys::guest_memory as memory;

/// Validate strict UTF-8 JSON and return its required graph storage size in bytes.
///
/// # Safety
/// Nonempty inputs must be initialized guest-owned memory outside the library's
/// stack/data, and remain unchanged for this call. The guest must be single-threaded.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn json_measure(pointer: u32, length: u32) -> u64 {
    let Some(input) = GuestRange::new(pointer, length) else {
        return failure(6, 0);
    };
    // SAFETY: bounds are checked; guest ownership and immutability are the ABI contract.
    let input = unsafe { input.bytes() };
    let input = match str::from_utf8(input) {
        Ok(input) => input,
        Err(error) => return failure(7, error.valid_up_to()),
    };
    outcome(measure(input))
}

fn outcome(result: Result<usize, Error>) -> u64 {
    match result {
        Ok(value) => u32::try_from(value).map_or_else(|_| failure(4, 0), u64::from),
        Err(error) => codec_failure(error),
    }
}

fn codec_failure(error: Error) -> u64 {
    match error {
        Error::Syntax(offset) => failure(1, offset),
        Error::UnpairedSurrogate(offset) => failure(2, offset),
        Error::Depth(offset) => failure(3, offset),
        Error::Capacity => failure(4, 0),
    }
}

fn failure(code: u32, detail: usize) -> u64 {
    (u64::from(code) << 32) | u64::from(detail as u32)
}
