//! Thrown values used as typed values: `trace.push(outcome.reason)` after a numeric `throw`.
use crate::runtime::{
    EXCEPTION_KIND, EXCEPTION_TAG, EXCEPTION_VALUE, TAG_NUMBER, TAG_STRING, THROWN_VALUE,
    TYPE_ERROR, from_static,
};

#[repr(C)]
struct Suppressed {
    base: perry_rt_sys::layout::exception::Exception,
    error: *mut u8,
    suppressed: *mut u8,
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_new(
    error: *mut u8,
    suppressed: *mut u8,
    message: *mut u8,
) -> *mut u8 {
    use perry_rt_sys::layout::exception::{Exception, SUPPRESSED_ERROR};
    let object = perry_rt_sys::object!(Suppressed; base.cause, base.owner, error, suppressed);
    // SAFETY: the allocation and reference map match Suppressed.
    unsafe {
        object.write(Suppressed {
            base: Exception {
                kind: SUPPRESSED_ERROR,
                tag: TAG_STRING,
                value: message as usize as u64,
                cause: core::ptr::null_mut(),
                owner: message,
            },
            error,
            suppressed,
        })
    };
    object.cast()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_error(exception: *mut u8) -> *mut u8 {
    if parts(exception).0 == perry_rt_sys::layout::exception::SUPPRESSED_ERROR {
        unsafe { (*exception.cast::<Suppressed>()).error }
    } else {
        core::ptr::null_mut()
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_prior(exception: *mut u8) -> *mut u8 {
    if parts(exception).0 == perry_rt_sys::layout::exception::SUPPRESSED_ERROR {
        unsafe { (*exception.cast::<Suppressed>()).suppressed }
    } else {
        core::ptr::null_mut()
    }
}

/// The kind, tag and value slot of an exception object.
fn parts(exception: *mut u8) -> (u32, u32, u64) {
    // SAFETY: compiled code passes exception objects.
    unsafe {
        (
            *(exception.add(EXCEPTION_KIND) as *const u32),
            *(exception.add(EXCEPTION_TAG) as *const u32),
            *(exception.add(EXCEPTION_VALUE) as *const u64),
        )
    }
}

/// Compare `Error` objects by identity and boxed thrown primitives by value.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_equal(left: *mut u8, right: *mut u8) -> u32 {
    use perry_rt_sys::layout::exception::*;
    let (left_kind, left_tag, left_value) = parts(left);
    let (right_kind, right_tag, right_value) = parts(right);
    if left_kind != THROWN_VALUE || right_kind != THROWN_VALUE {
        return u32::from(left == right);
    }
    if left_tag != right_tag {
        return 0;
    }
    u32::from(match left_tag {
        TAG_NUMBER => f64::from_bits(left_value) == f64::from_bits(right_value),
        TAG_UNDEFINED | TAG_NULL => true,
        TAG_STRING => {
            // SAFETY: both payloads are live strings.
            unsafe {
                crate::runtime::bytes(left_value as usize as *mut u8)
                    == crate::runtime::bytes(right_value as usize as *mut u8)
            }
        }
        TAG_BIGINT => {
            // SAFETY: both payloads are live integers.
            unsafe {
                crate::integers::std_bigint_compare(
                    left_value as usize as *const _,
                    right_value as usize as *const _,
                ) == 0
            }
        }
        TAG_JSON => {
            crate::json::std_json_strict_equal(
                left_value as usize as *mut u8,
                right_value as usize as *mut u8,
            ) != 0
        }
        _ => left_value == right_value,
    })
}

/// Compare a caught value with an integer without coercing other thrown values.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_bigint_equal(exception: *mut u8, value: *const u8) -> u32 {
    use perry_rt_sys::layout::exception::TAG_BIGINT;
    match parts(exception) {
        (THROWN_VALUE, TAG_BIGINT, integer) => {
            // SAFETY: the tag proves the payload is a live integer; compiled code supplies value.
            u32::from(unsafe {
                crate::integers::std_bigint_compare(integer as usize as *const _, value.cast()) == 0
            })
        }
        _ => 0,
    }
}

/// JavaScript String conversion of a caught value.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_display(exception: *mut u8) -> *mut u8 {
    use perry_rt_sys::{
        layout::{exception::*, numeric},
        static_text,
    };
    let (kind, tag, value) = parts(exception);
    if kind != THROWN_VALUE {
        let name = std_exception_name(exception);
        // SAFETY: the exception message and constructor name are live strings.
        unsafe {
            let message = crate::runtime::bytes(crate::runtime::exception_message(exception));
            if message.is_empty() {
                return name;
            }
            let name = crate::runtime::bytes(name);
            let mut text = crate::runtime::Buffer::new();
            text.reserve(name.len() + 2 + message.len());
            text.extend_from_slice(name);
            text.extend_from_slice(b": ");
            text.extend_from_slice(message);
            return text.into_string();
        }
    }
    let ptr = value as usize as *mut u8;
    match tag {
        TAG_STRING => ptr,
        TAG_NUMBER => crate::number::std_number_to_string(numeric::FLOAT, value),
        // SAFETY: the tag identifies a live bigint.
        TAG_BIGINT => unsafe { crate::integers::std_bigint_to_string(ptr.cast()) },
        TAG_JSON => crate::json::std_json_display(ptr),
        TAG_BOOLEAN => from_static(if value == 0 {
            static_text!("false")
        } else {
            static_text!("true")
        }),
        TAG_NULL => from_static(static_text!("null")),
        _ => from_static(static_text!("undefined")),
    }
}

macro_rules! exception_extract {
    ($($name:ident -> $ret:ty: $tag:path => |$val:ident| $ok:expr, else $msg:literal => $fallback:expr;)*) => {$(
        #[unsafe(no_mangle)]
        pub(crate) extern "C" fn $name(exception: *mut u8) -> $ret {
            match parts(exception) {
                (THROWN_VALUE, $tag, $val) => $ok,
                _ => {
                    perry_rt_sys::raise_static!(TYPE_ERROR, $msg);
                    $fallback
                }
            }
        }
    )*};
}

exception_extract! {
    std_exception_to_number -> f64: TAG_NUMBER => |bits| f64::from_bits(bits), else "Thrown value is not a number" => 0.0;
    std_exception_to_string -> *mut u8: TAG_STRING => |value| value as usize as *mut u8, else "Thrown value is not a string" => from_static(perry_rt_sys::static_text!(""));
    std_exception_to_bool -> u32: perry_rt_sys::layout::exception::TAG_BOOLEAN => |value| u32::from(value != 0), else "Thrown value is not a boolean" => 0;
}

/// `error.name`: the constructor's name of an `Error` object (thrown values have none).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_name(exception: *mut u8) -> *mut u8 {
    use perry_rt_sys::layout::exception::{ERROR, RANGE_ERROR, REFERENCE_ERROR, SYNTAX_ERROR};
    from_static(match parts(exception).0 {
        TYPE_ERROR => perry_rt_sys::static_text!("TypeError"),
        RANGE_ERROR => perry_rt_sys::static_text!("RangeError"),
        ERROR => perry_rt_sys::static_text!("Error"),
        REFERENCE_ERROR => perry_rt_sys::static_text!("ReferenceError"),
        perry_rt_sys::layout::exception::SUPPRESSED_ERROR => {
            perry_rt_sys::static_text!("SuppressedError")
        }
        SYNTAX_ERROR => perry_rt_sys::static_text!("SyntaxError"),
        perry_rt_sys::layout::exception::INVALID_CHARACTER_ERROR => {
            perry_rt_sys::static_text!("InvalidCharacterError")
        }
        _ => perry_rt_sys::static_text!(""),
    })
}
