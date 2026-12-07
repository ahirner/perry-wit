//! Thrown values used as typed values: `trace.push(outcome.reason)` after a numeric `throw`.
use crate::runtime::{TAG_STRING, THROWN_VALUE};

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
    let object = perry_rt_sys::object!(
        Suppressed;
        base.cause,
        base.owner,
        base.properties,
        error,
        suppressed
    );
    // SAFETY: the allocation and reference map match Suppressed.
    unsafe {
        object.write(Suppressed {
            base: Exception {
                kind: SUPPRESSED_ERROR,
                tag: TAG_STRING,
                value: message as usize as u64,
                cause: core::ptr::null_mut(),
                owner: message,
                properties: core::ptr::null_mut(),
            },
            error,
            suppressed,
        })
    };
    object.cast()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_error(exception: *mut u8) -> *mut u8 {
    if kind(exception) == perry_rt_sys::layout::exception::SUPPRESSED_ERROR {
        unsafe { (*exception.cast::<Suppressed>()).error }
    } else {
        core::ptr::null_mut()
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_prior(exception: *mut u8) -> *mut u8 {
    if kind(exception) == perry_rt_sys::layout::exception::SUPPRESSED_ERROR {
        unsafe { (*exception.cast::<Suppressed>()).suppressed }
    } else {
        core::ptr::null_mut()
    }
}

fn kind(exception: *mut u8) -> u32 {
    unsafe { (*exception.cast::<perry_rt_sys::layout::exception::Exception>()).kind }
}

/// JavaScript String conversion of a caught value.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_display(exception: *mut u8) -> *mut u8 {
    if kind(exception) == THROWN_VALUE {
        return crate::json::std_json_display(crate::json::reflection::std_json_from_exception(
            exception,
        ));
    }
    error_text(exception)
}

/// Error.prototype.toString of an error: its name, then its message after `": "` unless the
/// message is empty.
pub(crate) fn error_text(exception: *mut u8) -> *mut u8 {
    let name = std_exception_name(exception);
    // SAFETY: the exception message and constructor name are live strings.
    unsafe {
        let message = crate::runtime::bytes(crate::runtime::exception_message(exception));
        if message.is_empty() {
            return name;
        }
        let name = crate::runtime::bytes(name);
        crate::runtime::Buffer::join([name, message], b": ").into_string()
    }
}

/// `error.name`: the constructor's name of an `Error` object (thrown values have none).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_name(exception: *mut u8) -> *mut u8 {
    let mut name = crate::runtime::Buffer::new();
    if let Some(stem) = perry_rt_sys::layout::exception::error_stem(kind(exception)) {
        name.extend_from_slice(stem.as_bytes());
        name.extend_from_slice(b"Error");
    }
    // SAFETY: a UTF-8 stem and suffix.
    unsafe { name.into_string() }
}
