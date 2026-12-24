//! BigInt arithmetic linked independently of the dynamic value and view runtime.
#![no_std]

use core::cmp::Ordering;
use core::{ptr, slice};
use num_bigint::{BigInt, Sign};
use num_traits::{FromPrimitive, ToPrimitive};
use perry_rt_sys::{self as runtime, layout::Integer};

/// # Safety
/// `data` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_bigint_parse(data: *const u8, len: usize) -> *const Integer {
    parse_digits(unsafe { slice::from_raw_parts(data, len) }).map_or(ptr::null(), |v| v)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bigint_number_order(value: &Integer, number: f64) -> f64 {
    order_number(value, number).map_or(f64::NAN, |order| f64::from(order as i8))
}

const MAX_BITS: u64 = 1 << 30;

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

fn order_number(integer: &Integer, number: f64) -> Option<Ordering> {
    if !number.is_finite() {
        return 0.0f64.partial_cmp(&number);
    }
    Some(
        bigint(integer)
            .cmp(&BigInt::from_f64(number)?)
            .then_with(|| libm::trunc(number).total_cmp(&number)),
    )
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
binary!(std_bigint_mul, *);
binary!(std_bigint_and, &);
binary!(std_bigint_or, |);
binary!(std_bigint_xor, ^);

fn shift(value: &Integer, count: &Integer, left: bool) -> *mut Integer {
    let grows = left == (count.negative == 0) && !value.is_zero();
    let distance = bigint(count).magnitude().to_u64().unwrap_or(u64::MAX);
    let value = bigint(value);
    if !grows {
        return store(value >> distance);
    }
    if distance >= MAX_BITS {
        perry_rt_sys::raise_static!(runtime::RANGE_ERROR, "Maximum BigInt size exceeded");
        return ptr::null_mut();
    }
    store(value << distance)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bigint_shl(a: &Integer, b: &Integer) -> *mut Integer {
    shift(a, b, true)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_bigint_shr(a: &Integer, b: &Integer) -> *mut Integer {
    shift(a, b, false)
}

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

/// # Safety
/// `value` must point to a live integer including all its trailing limbs.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_bigint_to_number(value: *const Integer) -> f64 {
    let Some(number) = bigint(unsafe { &*value }).to_f64() else {
        panic!("BigInt conversion to f64 saturates");
    };
    number
}
