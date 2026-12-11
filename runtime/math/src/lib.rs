//! ECMAScript transcendental functions.
#![no_std]

#[cfg(not(target_arch = "wasm32"))]
extern crate std;

use perry_rt_sys as _;

macro_rules! math_exports {
    ($($name:ident($($arg:ident),+)),+ $(,)?) => {$(
        #[unsafe(export_name = concat!("std_math_", stringify!($name)))]
        pub(crate) extern "C" fn $name($($arg: f64),+) -> f64 {
            libm::$name($($arg),+)
        }
    )+};
}

math_exports! {
    expm1(x),
    log(x),
    log1p(x),
    log2(x),
    log10(x),
    cbrt(x),
    sin(x),
    cos(x),
    tan(x),
    asin(x),
    acos(x),
    atan(x),
    sinh(x),
    cosh(x),
    tanh(x),
    asinh(x),
    acosh(x),
    atanh(x),
    atan2(y, x),
}

#[unsafe(export_name = "std_math_exp")]
pub(crate) extern "C" fn exp(x: f64) -> f64 {
    if x == 1.0 {
        core::f64::consts::E
    } else {
        libm::exp(x)
    }
}
