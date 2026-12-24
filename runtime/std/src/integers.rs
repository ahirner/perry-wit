//! Immutable BigInts share the inline 64-bit transport header with compiler-emitted constants.
use crate::runtime;
use core::cmp::Ordering;

pub(crate) use runtime::layout::Integer;

pub(crate) fn parse(input: &[u8]) -> Option<&'static Integer> {
    unsafe { arithmetic::std_bigint_parse(input.as_ptr(), input.len()).as_ref() }
}

pub(crate) fn compare_number(value: &Integer, number: f64) -> Option<Ordering> {
    arithmetic::std_bigint_number_order(value, number).partial_cmp(&0.0)
}

pub(crate) use arithmetic::{
    std_bigint_add, std_bigint_and, std_bigint_compare, std_bigint_div, std_bigint_from_number,
    std_bigint_mul, std_bigint_or, std_bigint_pow, std_bigint_rem, std_bigint_shl, std_bigint_shr,
    std_bigint_sub, std_bigint_to_number, std_bigint_xor,
};

/// `value` in decimal.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bigint_display(value: &Integer) -> *mut u8 {
    digits(value, 10)
}

/// `value` in the integer `radix` from 2 to 36 that `builtins.ts` checks.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bigint_to_string(value: &Integer, radix: f64) -> *mut u8 {
    digits(value, radix as u32)
}

/// `value` in `radix`, one copy for display and `toString(radix)`. Dividing the limbs needs no
/// BigInt arithmetic, so it links none of num-bigint.
#[inline(never)]
fn digits(value: &Integer, radix: u32) -> *mut u8 {
    let negative = value.negative != 0;
    if value.extra_len == 0 {
        let mut digits = [0; 66];
        return runtime::from_bytes(runtime::number::format_integer(
            value.magnitude,
            negative,
            radix,
            &mut digits,
        ));
    }
    // SAFETY: a runtime integer holds `extra_len` limbs after its inline magnitude.
    let limbs = unsafe { value.limbs() };
    // Division needs one mutable copy; the integer itself is immutable.
    let quotient = runtime::alloc(core::mem::size_of_val(limbs) as u32).cast::<u32>();
    // SAFETY: fresh storage for `limbs.len()` limbs, owned here.
    let quotient = unsafe { core::slice::from_raw_parts_mut(quotient, limbs.len()) };
    quotient.copy_from_slice(limbs);
    let mut len = quotient.len();
    let mut digits = runtime::Buffer::new();
    while len != 0 {
        let mut remainder = 0u64;
        for limb in quotient.iter_mut().take(len).rev() {
            let dividend = (remainder << 32) | u64::from(*limb);
            *limb = (dividend / u64::from(radix)) as u32;
            remainder = dividend % u64::from(radix);
        }
        let digit = remainder as u8;
        digits.push(if digit < 10 {
            b'0' + digit
        } else {
            b'a' - 10 + digit
        });
        len = quotient
            .iter()
            .take(len)
            .rposition(|&limb| limb != 0)
            .map_or(0, |last| last + 1);
    }
    if negative {
        digits.push(b'-');
    }
    digits.as_mut_slice().reverse();
    // SAFETY: the buffer holds ASCII digits and a sign.
    unsafe { digits.into_string() }
}

mod arithmetic {
    use super::Integer;
    // Native tests link the same ABI directly.
    #[cfg(not(target_arch = "wasm32"))]
    use perry_bigint as _;

    #[cfg_attr(target_arch = "wasm32", link(wasm_import_module = "__perry_helper"))]
    unsafe extern "C" {
        pub(super) fn std_bigint_parse(input: *const u8, len: usize) -> *const Integer;
        pub(super) safe fn std_bigint_number_order(value: &Integer, number: f64) -> f64;
        pub(crate) safe fn std_bigint_from_number(value: f64) -> *mut Integer;
        pub(crate) safe fn std_bigint_add(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_sub(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_mul(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_and(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_or(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_xor(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_shl(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_shr(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_div(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_rem(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_pow(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_compare(a: &Integer, b: &Integer) -> i32;
        pub(crate) fn std_bigint_to_number(value: *const Integer) -> f64;
    }
}
