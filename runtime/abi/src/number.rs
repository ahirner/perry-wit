//! Numeric tokens and exact integer conversion shared by JSON and text-number built-ins.

use crate::layout::numeric::Tag;

mod big;
mod decimal;
#[cfg(test)]
mod tests;
pub use big::Big;
pub use decimal::{DecimalLiteral, DecimalSyntax, scan_decimal, split_sign};

/// Decimal facts used to recognize and convert exact integers.
#[derive(Default, Clone, Copy)]
pub struct Decimal {
    count: usize,
    trailing: usize,
    fraction_digits: i64,
}

impl Decimal {
    fn digit(&mut self, byte: u8, fractional: bool) {
        self.fraction_digits += i64::from(fractional);
        if self.count == 0 && byte == b'0' {
            return;
        }
        self.count += 1;
        self.trailing = if byte == b'0' { self.trailing + 1 } else { 0 };
    }

    pub fn finish_u64(&self, mantissa: &[u8], negative: bool, exponent: i64) -> Option<u64> {
        let significant = self.count - self.trailing;
        if significant == 0 {
            return Some(0);
        }
        if negative {
            return None;
        }
        let exponent10 = exponent - self.fraction_digits + self.trailing as i64;
        if exponent10 < 0 || significant as i64 + exponent10 > 20 {
            return None;
        }
        let mut value = 0u64;
        for digit in Digits::new(mantissa).iter().take(significant) {
            value = value.checked_mul(10)?.checked_add(u64::from(digit))?;
        }
        for _ in 0..exponent10 {
            value = value.checked_mul(10)?;
        }
        Some(value)
    }

    pub fn finish_i64(&self, mantissa: &[u8], negative: bool, exponent: i64) -> Option<i64> {
        let significant = self.count - self.trailing;
        if significant == 0 {
            return Some(0);
        }
        let mag = self.finish_u64(mantissa, false, exponent)?;
        if negative {
            i64::MIN.checked_add_unsigned((1u64 << 63).checked_sub(mag)?)
        } else {
            i64::try_from(mag).ok()
        }
    }
}

/// The exponent part (`e+12`), saturated far outside the double range.
fn parse_exponent(part: &[u8]) -> i64 {
    let Some((_, rest)) = part.split_first() else {
        return 0;
    };
    let (negative, rest) = split_sign(rest);
    let mut value = 0i64;
    for &digit in rest {
        value = (value * 10 + i64::from(digit - b'0')).min(1 << 40);
    }
    if negative { -value } else { value }
}

/// The significant digits of a mantissa (no sign, no exponent), skipping the point and
/// leading zeros.
struct Digits<'a> {
    text: &'a [u8],
}

impl<'a> Digits<'a> {
    fn new(mantissa: &'a [u8]) -> Self {
        let start = mantissa
            .iter()
            .position(|&b| b != b'0' && b != b'.')
            .unwrap_or(mantissa.len());
        Digits {
            text: &mantissa[start..],
        }
    }

    fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        self.text
            .iter()
            .filter(|&&b| b != b'.')
            .map(|&b| u32::from(b - b'0'))
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Number {
    Float(f64),
    Signed(i64),
    Unsigned(u64),
}

/// One bit per possible comparison outcome. Equal nullish values admit equality only.
#[repr(i32)]
#[derive(Clone, Copy)]
pub enum Relation {
    Less = 1,
    Equal = 2,
    Greater = 4,
    Unordered = 8,
    SameAbsence = 16,
}

impl Relation {
    pub fn order_mask(order: Option<core::cmp::Ordering>) -> i32 {
        order.map_or(Self::Unordered as i32, |order| 1 << (order as i32 + 1))
    }
}

impl Number {
    pub fn same_value(self, other: Self, signed_zero: bool) -> bool {
        let (a, b) = (self.as_f64(), other.as_f64());
        if a == 0.0 && b == 0.0 {
            !signed_zero || a.is_sign_negative() == b.is_sign_negative()
        } else {
            self.order(other) == Some(core::cmp::Ordering::Equal) || (a.is_nan() && b.is_nan())
        }
    }

    /// Exact order across integer and floating representations, including integers above 2^53.
    pub fn order(self, other: Self) -> Option<core::cmp::Ordering> {
        use core::cmp::Ordering::{self, Equal, Greater, Less};
        fn unsigned_float(integer: u64, float: f64) -> Option<Ordering> {
            if float.is_nan() {
                return None;
            }
            if float < 0.0 {
                return Some(Greater);
            }
            if float >= u64::MAX as f64 {
                return Some(Less);
            }
            let floor = float as u64;
            Some(match integer.cmp(&floor) {
                Equal if (floor as f64) < float => Less,
                order => order,
            })
        }
        match (self, other) {
            (Self::Signed(a), Self::Signed(b)) => Some(a.cmp(&b)),
            (Self::Unsigned(a), Self::Unsigned(b)) => Some(a.cmp(&b)),
            (Self::Signed(a), Self::Unsigned(b)) => Some(i128::from(a).cmp(&i128::from(b))),
            (Self::Float(a), Self::Float(b)) => a.partial_cmp(&b),
            (Self::Signed(a), Self::Float(b)) if a < 0 => {
                unsigned_float(a.unsigned_abs(), -b).map(Ordering::reverse)
            }
            (Self::Signed(a), Self::Float(b)) => unsigned_float(a as u64, b),
            (Self::Unsigned(a), Self::Float(b)) => unsigned_float(a, b),
            _ => other.order(self).map(Ordering::reverse),
        }
    }

    /// Explicit numeric conversion may round exact integer payloads.
    pub fn as_f64(self) -> f64 {
        match self {
            Self::Float(value) => value,
            Self::Signed(value) => value as f64,
            Self::Unsigned(value) => value as f64,
        }
    }

    /// A native slot observes a double or an exact integer. Negative zero must keep its sign.
    #[inline]
    pub fn projections(self) -> (u64, Option<i128>) {
        let bits = self.as_f64().to_bits();
        let whole = match self {
            Self::Signed(n) => Some(i128::from(n)),
            Self::Unsigned(n) => Some(i128::from(n)),
            Self::Float(n) => {
                let x = n as i128;
                ((x as f64).to_bits() == bits).then_some(x)
            }
        };
        (bits, whole)
    }

    /// ECMAScript ToInt32 over a represented number.
    pub fn to_int32(self) -> i32 {
        match self {
            Number::Signed(value) => value as i32,
            Number::Unsigned(value) => value as i32,
            Number::Float(value) => {
                if value.abs() < (1u64 << 63) as f64 {
                    return value as i64 as i32;
                }
                // Above i64 range only low significand bits survive modulo 2^32.
                // The exponent of a non-finite value also shifts them all out.
                let bits = value.to_bits();
                let shift = ((bits >> 52) & 0x7ff) as u32 - (1023 + 52);
                let low = (bits as i32).checked_shl(shift).unwrap_or(0);
                if (bits >> 63) != 0 {
                    low.wrapping_neg()
                } else {
                    low
                }
            }
        }
    }

    /// The number a tagged payload carries. Fixed-width payloads arrive sign- or zero-extended
    /// to 64 bits, so they share the exact 64-bit representations.
    pub fn from_numeric(tag: Tag, bits: u64) -> Self {
        match (tag.integer_signed(), tag) {
            (Some(true), _) => Self::Signed(bits as i64),
            (Some(false), _) => Self::Unsigned(bits),
            (_, Tag::Null) => Self::Float(0.0),
            (_, Tag::Undefined | Tag::Omitted) => Self::Float(f64::NAN),
            _ => Self::Float(f64::from_bits(bits)),
        }
    }

    pub fn into_numeric(self) -> (i32, u64) {
        match self {
            Self::Float(value) => (crate::layout::numeric::FLOAT, value.to_bits()),
            Self::Signed(value) => (crate::layout::numeric::SIGNED, value as u64),
            Self::Unsigned(value) => (crate::layout::numeric::UNSIGNED, value),
        }
    }
}

/// ECMAScript WhiteSpace and LineTerminator code points.
pub fn space(scalar: char) -> bool {
    let mut bytes = [0; 4];
    crate::whitespace::prefix(scalar.encode_utf8(&mut bytes).as_bytes()) != 0
}

pub fn ascii_digit(byte: u8, radix: u32) -> Option<u32> {
    let digit = match byte {
        b'0'..=b'9' => u32::from(byte - b'0'),
        b'a'..=b'z' => u32::from(byte - b'a') + 10,
        b'A'..=b'Z' => u32::from(byte - b'A') + 10,
        _ => return None,
    };
    (digit < radix).then_some(digit)
}

/// Format any 64-bit magnitude into `digits`, which has room for a sign and all 64 binary digits.
/// Callers pass a constant radix or one `builtins.ts` checked to be from 2 to 36.
pub fn format_integer(magnitude: u64, negative: bool, radix: u32, digits: &mut [u8; 66]) -> &[u8] {
    debug_assert!((2..=36).contains(&radix), "invalid radix");
    let mut magnitude = magnitude;
    let mut at = digits.len();
    loop {
        at -= 1;
        let digit = (magnitude % u64::from(radix)) as u8;
        digits[at] = if digit < 10 {
            b'0' + digit
        } else {
            b'a' + digit - 10
        };
        magnitude /= u64::from(radix);
        if magnitude == 0 {
            break;
        }
    }
    if negative {
        at -= 1;
        digits[at] = b'-';
    }
    &digits[at..]
}

/// ECMAScript `parseInt(string, radix)` under the 64-bit exact integer contract.
pub fn parse_integer(input: &str, radix: Number) -> Number {
    let trimmed = input.trim_start_matches(space).as_bytes();
    let (negative, mut rest) = split_sign(trimmed);
    let r = radix.to_int32();
    let (radix, strip_prefix) = if r == 0 {
        (10u32, true)
    } else if !(2..=36).contains(&r) {
        return Number::Float(f64::NAN);
    } else {
        (r as u32, r == 16)
    };
    let radix =
        if strip_prefix && rest.len() >= 2 && rest[0] == b'0' && matches!(rest[1], b'x' | b'X') {
            rest = &rest[2..];
            16
        } else {
            radix
        };
    let limit = if negative { 1u64 << 63 } else { u64::MAX };
    let mut count = 0usize;
    let mut magnitude = 0u64;
    let mut overflow = false;
    for &byte in rest {
        let Some(digit) = ascii_digit(byte, radix) else {
            break;
        };
        count += 1;
        if !overflow {
            if let Some(next) = magnitude
                .checked_mul(u64::from(radix))
                .and_then(|v| v.checked_add(u64::from(digit)))
                .filter(|&v| v <= limit)
            {
                magnitude = next;
            } else {
                overflow = true;
            }
        }
    }
    if count == 0 || overflow {
        Number::Float(f64::NAN)
    } else if negative {
        if magnitude == 0 {
            Number::Float(-0.0)
        } else {
            Number::Signed(magnitude.wrapping_neg() as i64)
        }
    } else if magnitude <= i64::MAX as u64 {
        Number::Signed(magnitude as i64)
    } else {
        Number::Unsigned(magnitude)
    }
}

/// ECMAScript StringToNumber.
pub fn string_to_number(bytes: &[u8]) -> f64 {
    let trimmed = crate::whitespace::trim_bytes(bytes);
    if trimmed.is_empty() {
        return 0.0;
    }
    if let [b'0', prefix, digits @ ..] = trimmed
        && !digits.is_empty()
    {
        let radix = match prefix {
            b'x' | b'X' => Some(16u32),
            b'o' | b'O' => Some(8u32),
            b'b' | b'B' => Some(2u32),
            _ => None,
        };
        if let Some(radix) = radix {
            let mut value = 0.0f64;
            for &byte in digits {
                let Some(digit) = ascii_digit(byte, radix) else {
                    return f64::NAN;
                };
                value = value * f64::from(radix) + f64::from(digit);
            }
            return value;
        }
    }
    let (negative, rest) = split_sign(trimmed);
    if rest == b"Infinity" {
        return if negative {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        };
    }
    let Ok(literal) = scan_decimal::<false>(rest, DecimalSyntax::Prefix) else {
        return f64::NAN;
    };
    if literal.consumed != rest.len() {
        return f64::NAN;
    }
    literal.float(negative).unwrap_or(f64::NAN)
}

/// Bytes [to_fixed] may write: a sign, 21 integer digits, a point and 100 fraction digits.
pub const FIXED_CAPACITY: usize = 123;

/// `Number.prototype.toFixed` for a finite `value` below 1e21 in magnitude and `digits` up to
/// 100: the decimal nearest the exact binary value, a tie taking the larger magnitude.
pub fn to_fixed(value: f64, digits: u8, out: &mut [u8; FIXED_CAPACITY]) -> &[u8] {
    let bits = value.abs().to_bits();
    let (exponent, fraction) = ((bits >> 52) as i32, bits & ((1 << 52) - 1));
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | 1 << 52, exponent - 1075)
    };
    // Below 2^70 · 10^100, so 16 limbs hold every scaled value.
    let mut scaled = Big::<16>::from_u64(mantissa);
    for _ in 0..digits {
        scaled.mul_add(10, 0);
    }
    if power >= 0 {
        scaled.shl(power.unsigned_abs());
    } else {
        // Keep the first discarded bit, then round on it.
        let mut shift = power.unsigned_abs() - 1;
        while shift > 0 {
            let step = shift.min(31);
            scaled.div_rem_u32(1 << step);
            shift -= step;
        }
        if scaled.div_rem_u32(2) != 0 {
            scaled.mul_add(1, 1);
        }
    }
    let mut reversed = [0u8; FIXED_CAPACITY];
    let mut count = 0;
    for slot in &mut reversed {
        *slot = b'0' + scaled.div_rem_u32(10) as u8;
        count += 1;
        if scaled.is_zero() {
            break;
        }
    }
    let fraction = usize::from(digits);
    let total = count.max(fraction + 1);
    let body = core::iter::repeat_n(b'0', total - count)
        .chain(reversed[..count].iter().rev().copied())
        .enumerate()
        .flat_map(|(index, digit)| {
            (fraction > 0 && index == total - fraction)
                .then_some(b'.')
                .into_iter()
                .chain(core::iter::once(digit))
        });
    let text = (value < 0.0).then_some(b'-').into_iter().chain(body);
    let len = out
        .iter_mut()
        .zip(text)
        .map(|(slot, byte)| *slot = byte)
        .count();
    &out[..len]
}

/// ECMAScript `ToIntegerOrInfinity`, saturated to `i64`.
pub fn integer(value: f64) -> i64 {
    if value.is_nan() {
        0
    } else if value >= 9.0e18 {
        i64::MAX
    } else if value <= -9.0e18 {
        i64::MIN
    } else {
        value as i64
    }
}

/// Resolve a relative index (`slice`, `subarray`), counting negative values from the end and clamping to `len`.
pub fn relative(value: f64, len: u64) -> u64 {
    let value = integer(value);
    if value < 0 {
        (len as i64).saturating_add(value).max(0) as u64
    } else {
        (value as u64).min(len)
    }
}
