//! The `Math` functions that V8 computes without a platform library, reproduced bit for bit:
//! `hypot` as V8 sums, the roundings to narrower formats and `clz32`. V8 takes the other
//! transcendental functions from fdlibm and glibc, which `libm` does not match.
use perry_rt_sys::layout::array;

/// `base ** exponent` of two numbers: IEEE pow, except that a NaN exponent, or an infinite one
/// on a base of magnitude 1, gives NaN.
pub(crate) fn pow(base: f64, exponent: f64) -> f64 {
    if exponent.is_nan() || base.abs() == 1.0 && exponent.is_infinite() {
        f64::NAN
    } else {
        libm::pow(base, exponent)
    }
}

/// `Math.hypot` of the numbers in `values`, which V8 scales by the largest magnitude and sums
/// with compensation.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_math_hypot(values: &array::Header) -> f64 {
    // SAFETY: a live array of `len` numbers.
    let values = unsafe { core::slice::from_raw_parts(values.data, values.len as usize) };
    let values = values.iter().map(|&bits| f64::from_bits(bits));
    let max = values.clone().map(f64::abs).fold(0.0, f64::max);
    if max == f64::INFINITY {
        return f64::INFINITY;
    }
    if values.clone().any(f64::is_nan) {
        return f64::NAN;
    }
    if max == 0.0 {
        return 0.0;
    }
    let (mut sum, mut compensation) = (0.0, 0.0);
    for value in values {
        let scaled = value.abs() / max;
        let summand = scaled * scaled - compensation;
        let preliminary = sum + summand;
        compensation = (preliminary - sum) - summand;
        sum = preliminary;
    }
    libm::sqrt(sum) * max
}

/// `Math.fround`: the nearest single-precision value, ties to even.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_math_fround(x: f64) -> f64 {
    f64::from(x as f32)
}

/// `Math.f16round`: the nearest half-precision value, ties to even, a multiple of the binade's
/// quantum, which is 2^-24 below the smallest normal 2^-14. Past the largest finite 65504 it
/// is infinite.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_math_f16round(x: f64) -> f64 {
    if x.is_nan() {
        return x;
    }
    let magnitude = x.abs();
    let binade = ((magnitude.to_bits() >> 52) as i32 - 1023).max(-14);
    let quantum = f64::from_bits(((binade - 10 + 1023) as u64) << 52);
    let rounded = libm::rint(magnitude / quantum) * quantum;
    let rounded = if rounded > 65504.0 {
        f64::INFINITY
    } else {
        rounded
    };
    libm::copysign(rounded, x)
}

/// `Math.clz32`: the leading zero bits of ToUint32 of `x`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_math_clz32(x: f64) -> f64 {
    f64::from(
        perry_rt_sys::number::Number::Float(x)
            .to_int32()
            .leading_zeros(),
    )
}
