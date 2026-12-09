//! Immutable BigInts share the inline 64-bit transport header with compiler-emitted constants.
use crate::runtime;
use core::cmp::Ordering;

pub(crate) use runtime::layout::Integer;

pub(crate) fn parse(input: &[u8]) -> Option<&'static Integer> {
    unsafe { arithmetic::std_bigint_parse(input.as_ptr(), input.len()).as_ref() }
}

pub(crate) fn compare_number(value: &Integer, number: runtime::number::Number) -> Option<Ordering> {
    let (tag, bits) = number.into_numeric();
    arithmetic::std_bigint_number_order(value, tag, bits).partial_cmp(&0.0)
}

pub(crate) use arithmetic::{
    std_bigint_add, std_bigint_compare, std_bigint_div, std_bigint_from_number, std_bigint_mul,
    std_bigint_pow, std_bigint_rem, std_bigint_sub, std_bigint_to_number,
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

/// `value` in `radix`, inlined so that decimal display divides by a constant. Dividing the
/// limbs needs no BigInt arithmetic, so it links none of num-bigint.
#[inline(always)]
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

#[cfg(all(target_arch = "wasm32", not(feature = "bigint")))]
mod arithmetic {
    use super::Integer;
    #[link(wasm_import_module = "__perry_helper")]
    unsafe extern "C" {
        pub(super) fn std_bigint_parse(input: *const u8, len: usize) -> *const Integer;
        pub(super) safe fn std_bigint_number_order(value: &Integer, tag: i32, bits: u64) -> f64;
        pub(crate) safe fn std_bigint_from_number(value: f64) -> *mut Integer;
        pub(crate) safe fn std_bigint_add(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_sub(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_mul(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_div(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_rem(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_pow(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_compare(a: &Integer, b: &Integer) -> i32;
        pub(crate) fn std_bigint_to_number(value: *const Integer) -> f64;
    }
}

#[cfg(any(not(target_arch = "wasm32"), feature = "bigint"))]
mod arithmetic {
    use super::*;
    use core::{ptr, slice};
    use num_bigint::{BigInt, Sign};
    use num_traits::{FromPrimitive, ToPrimitive};

    #[unsafe(no_mangle)]
    pub(super) unsafe extern "C" fn std_bigint_parse(
        data: *const u8,
        len: usize,
    ) -> *const Integer {
        parse_digits(unsafe { slice::from_raw_parts(data, len) }).map_or(ptr::null(), |v| v)
    }

    #[unsafe(no_mangle)]
    pub(super) extern "C" fn std_bigint_number_order(value: &Integer, tag: i32, bits: u64) -> f64 {
        let Ok(tag) = runtime::layout::numeric::Tag::try_from(tag) else {
            perry_rt_sys::raise_static!(runtime::TYPE_ERROR, "Invalid numeric tag");
            return f64::NAN;
        };
        order_number(value, runtime::number::Number::from_numeric(tag, bits))
            .map_or(f64::NAN, |order| f64::from(order as i8))
    }

    fn bigint(value: &Integer) -> BigInt {
        let sign = if value.negative == 0 {
            Sign::Plus
        } else {
            Sign::Minus
        };
        BigInt::from_slice(sign, unsafe { value.limbs() })
    }

    fn store(value: BigInt) -> &'static mut Integer {
        let digits = value.iter_u32_digits();
        let extra = digits.len().saturating_sub(2);
        let size = 16 + extra * 4;
        let result = runtime::alloc(size as u32).cast::<Integer>();
        unsafe {
            result.write(Integer {
                negative: u32::from(value.sign() == Sign::Minus),
                extra_len: extra as u32,
                magnitude: 0,
            });
            let limbs = ptr::addr_of_mut!((*result).magnitude).cast::<u32>();
            for (index, digit) in digits.enumerate() {
                limbs.add(index).write(digit);
            }
            &mut *result
        }
    }

    fn parse_digits(input: &[u8]) -> Option<&'static mut Integer> {
        let input = runtime::whitespace::trim_bytes(input);
        if input.is_empty() {
            return Some(store(BigInt::ZERO));
        }
        let (negative, radix, digits) = match input {
            [b'0', b'x' | b'X', rest @ ..] => (false, 16, rest),
            [b'0', b'o' | b'O', rest @ ..] => (false, 8, rest),
            [b'0', b'b' | b'B', rest @ ..] => (false, 2, rest),
            [sign @ (b'-' | b'+'), rest @ ..] => (*sign == b'-', 10, rest),
            _ => (false, 10, input),
        };
        if !digits.iter().all(|&c| char::from(c).is_digit(radix)) {
            return None;
        }
        let value = BigInt::parse_bytes(digits, radix)?;
        Some(store(if negative { -value } else { value }))
    }

    fn order_number(integer: &Integer, number: runtime::number::Number) -> Option<Ordering> {
        use runtime::number::Number::*;
        let value = bigint(integer);
        Some(match number {
            Signed(n) => value.cmp(&n.into()),
            Unsigned(n) => value.cmp(&n.into()),
            Float(n) if n.is_nan() => return None,
            Float(n) if n.is_infinite() => 0.0f64.partial_cmp(&n)?,
            Float(n) => value
                .cmp(&BigInt::from_f64(n)?)
                .then_with(|| libm::trunc(n).total_cmp(&n)),
        })
    }

    #[unsafe(no_mangle)]
    pub(crate) extern "C" fn std_bigint_from_number(value: f64) -> *mut Integer {
        if !value.is_finite()
            || libm::trunc(value) != value
            || libm::fabs(value) >= 18446744073709551616.0
        {
            perry_rt_sys::raise_static!(
                runtime::RANGE_ERROR,
                "BigInt conversion requires an integer within the 64-bit transport domain"
            );
            return ptr::null_mut();
        }
        store(BigInt::from(value as i128))
    }

    #[unsafe(no_mangle)]
    pub(crate) extern "C" fn std_bigint_negate(value: &Integer) -> *mut Integer {
        store(-bigint(value))
    }

    macro_rules! binary {
    ($name:ident, $op:tt) => {
        #[unsafe(no_mangle)]
        pub(crate) extern "C" fn $name(a: &Integer, b: &Integer) -> *mut Integer {
            store(bigint(a) $op bigint(b))
        }
    };
}
    #[cfg(not(target_arch = "wasm32"))]
    binary!(std_bigint_add, +);
    #[cfg(not(target_arch = "wasm32"))]
    binary!(std_bigint_sub, -);
    #[cfg(target_arch = "wasm32")]
    #[link(wasm_import_module = "__perry_helper")]
    unsafe extern "C" {
        pub(crate) safe fn std_bigint_add(a: &Integer, b: &Integer) -> *mut Integer;
        pub(crate) safe fn std_bigint_sub(a: &Integer, b: &Integer) -> *mut Integer;
    }
    binary!(std_bigint_mul, *);

    #[unsafe(no_mangle)]
    pub(crate) extern "C" fn std_bigint_compare(a: &Integer, b: &Integer) -> i32 {
        bigint(a).cmp(&bigint(b)) as i32
    }

    fn divide(a: &Integer, b: &Integer, remainder: bool) -> *mut Integer {
        if b.is_zero() {
            perry_rt_sys::raise_static!(runtime::RANGE_ERROR, "Division by zero");
            return ptr::null_mut();
        }
        let (a, b) = (bigint(a), bigint(b));
        store(if remainder { a % b } else { a / b })
    }

    #[unsafe(no_mangle)]
    pub(crate) extern "C" fn std_bigint_div(a: &Integer, b: &Integer) -> *mut Integer {
        divide(a, b, false)
    }

    #[unsafe(no_mangle)]
    pub(crate) extern "C" fn std_bigint_rem(a: &Integer, b: &Integer) -> *mut Integer {
        divide(a, b, true)
    }

    #[unsafe(no_mangle)]
    pub(crate) extern "C" fn std_bigint_pow(base: &Integer, power: &Integer) -> *mut Integer {
        if power.negative != 0 {
            perry_rt_sys::raise_static!(runtime::RANGE_ERROR, "Negative exponent");
            return ptr::null_mut();
        }
        if power.is_zero() {
            return std_bigint_from_number(1.0);
        }
        if base.extra_len == 0 && base.magnitude <= 1 {
            return std_bigint_from_number(if base.negative != 0 && power.magnitude & 1 != 0 {
                -1.0
            } else {
                base.magnitude as f64
            });
        }
        let Some(exponent) = bigint(power).to_u32() else {
            perry_rt_sys::raise_static!(runtime::RANGE_ERROR, "BigInt exceeds addressable memory");
            return ptr::null_mut();
        };
        store(bigint(base).pow(exponent))
    }

    #[unsafe(no_mangle)]
    pub(crate) unsafe extern "C" fn std_bigint_to_number(value: *const Integer) -> f64 {
        let Some(number) = bigint(unsafe { &*value }).to_f64() else {
            panic!("BigInt conversion to f64 saturates");
        };
        number
    }
}
