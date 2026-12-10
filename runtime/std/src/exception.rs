//! Errors and other thrown values used as typed values: `trace.push(outcome.reason)` after a
//! numeric `throw`. An error's struct holds its message and cause until the first property
//! operation on a dynamic view of it moves them to its own properties
//! ([crate::json::reflection::std_error_properties]), which typed reads read from then on.
use crate::json::reflection::{self, primitive_text, std_json_from_exception};
use crate::json::{
    ErrorField, Json, error_field, has_property, is_object, read_data, std_json_display,
};
use crate::runtime::{TAG_STRING, TYPE_ERROR};
use core::ptr::null_mut;
use perry_rt_sys::layout::exception::{
    Exception, HAS_CAUSE, SUPPRESSED_ERROR, TAG_BIGINT, TAG_JSON, TAG_UNDEFINED, THROWN_VALUE,
};
use perry_rt_sys::messages::{self, Message};

#[repr(C)]
struct Suppressed {
    base: Exception,
    error: *mut u8,
    suppressed: *mut u8,
}

/// `new SuppressedError(error, suppressed, message)`, without a message of its own for a null
/// `message`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_new(
    error: *mut u8,
    suppressed: *mut u8,
    message: *mut u8,
) -> *mut u8 {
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
                tag: if message.is_null() {
                    TAG_UNDEFINED
                } else {
                    TAG_STRING
                },
                value: message as usize as u64,
                cause: null_mut(),
                owner: message,
                properties: null_mut(),
                flags: 0,
            },
            error,
            suppressed,
        })
    };
    object.cast()
}

/// The dynamic view of `exception` once a property operation moved its own properties, which
/// typed reads then read through it.
fn viewed(exception: *mut u8) -> Option<Json> {
    // SAFETY: a live exception object.
    let properties = unsafe { (*exception.cast::<Exception>()).properties };
    (!properties.is_null()).then(|| reflection::exception_view(exception))
}

/// `error.error` of a `SuppressedError`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_error(exception: *mut u8) -> *mut u8 {
    suppressed_field(exception, b"error", |error| error.error)
}

/// `error.suppressed` of a `SuppressedError`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_prior(exception: *mut u8) -> *mut u8 {
    suppressed_field(exception, b"suppressed", |error| error.suppressed)
}

/// [std_suppressed_error] in a program that makes no dynamic view of an error.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_error_plain(exception: *mut u8) -> *mut u8 {
    struct_field(exception, |error| error.error)
}

/// [std_suppressed_prior] in a program that makes no dynamic view of an error.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_suppressed_prior_plain(exception: *mut u8) -> *mut u8 {
    struct_field(exception, |error| error.suppressed)
}

fn suppressed_field(exception: *mut u8, key: &[u8], field: fn(&Suppressed) -> *mut u8) -> Json {
    match viewed(exception) {
        Some(view) => read_data(view, key).unwrap_or(null_mut()),
        None => struct_field(exception, field),
    }
}

fn struct_field(exception: *mut u8, field: fn(&Suppressed) -> *mut u8) -> Json {
    if kind(exception) != SUPPRESSED_ERROR {
        return null_mut();
    }
    // SAFETY: an exception of this kind is a `Suppressed`.
    field(unsafe { &*exception.cast::<Suppressed>() })
}

fn kind(exception: *mut u8) -> u32 {
    unsafe { (*exception.cast::<Exception>()).kind }
}

/// JavaScript String conversion of a caught value.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_display(exception: *mut u8) -> *mut u8 {
    match reflection::thrown_value(exception) {
        Some(value) => std_json_display(value),
        None => std_error_text(exception),
    }
}

/// [std_exception_display] in a program that makes no dynamic view of an error.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_display_plain(exception: *mut u8) -> *mut u8 {
    match reflection::thrown_value(exception) {
        Some(value) => std_json_display(value),
        None => error_string(
            kind_name(exception),
            crate::runtime::exception_message(exception),
        ),
    }
}

/// Reachable numeric throw tags determine which decimal formatters the component needs.
fn bigint_display<const FLOAT: bool>(exception: *mut u8) -> *mut u8 {
    // SAFETY: an exception tagged BigInt retains the original Integer in its owner.
    let thrown = unsafe { &*exception.cast::<Exception>() };
    if thrown.kind == THROWN_VALUE && thrown.tag == TAG_BIGINT {
        return crate::integers::std_bigint_display(unsafe { &*thrown.owner.cast() });
    }
    crate::runtime::exception_display::<FLOAT>(exception)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_display_bigint(exception: *mut u8) -> *mut u8 {
    bigint_display::<false>(exception)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_display_numeric(exception: *mut u8) -> *mut u8 {
    bigint_display::<true>(exception)
}

/// [std_exception_name] in a program that makes no dynamic view of an error.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_name_plain(exception: *mut u8) -> *mut u8 {
    kind_name(exception)
}

/// Gives the new error `exception` the `cause` of `options` when that object has one, as the
/// `Error` constructors do.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_cause_from(exception: *mut u8, options: Json) {
    if !is_object(options) || !has_property(options, b"cause") {
        return;
    }
    let Some(cause) = read_data(options, b"cause") else {
        return;
    };
    // SAFETY: a live exception object that no view reached yet.
    let error = unsafe { &mut *exception.cast::<Exception>() };
    error.cause = cause;
    error.flags |= HAS_CAUSE;
}

/// Error.prototype.toString of an error: its name, then its message after `": "` unless the
/// message is empty. Null after a raise.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_error_text(exception: *mut u8) -> *mut u8 {
    match viewed(exception) {
        Some(view) => std_json_error_to_string(view),
        None => error_string(
            kind_name(exception),
            crate::runtime::exception_message(exception),
        ),
    }
}

/// `name: message`, or the one of the strings `name` and `message` that is not empty.
fn error_string(name: *mut u8, message: *mut u8) -> *mut u8 {
    // SAFETY: both are live strings.
    let (name_text, message_text) =
        unsafe { (crate::runtime::bytes(name), crate::runtime::bytes(message)) };
    if message_text.is_empty() {
        name
    } else if name_text.is_empty() {
        message
    } else {
        let text = crate::runtime::Buffer::join([name_text, message_text], b": ");
        // SAFETY: UTF-8 parts.
        unsafe { text.into_string() }
    }
}

/// `Error.prototype.toString` of `value`: its name, `Error` when undefined, and its message,
/// empty when undefined, as [error_string] joins them. Null after a raise.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_error_to_string(value: Json) -> *mut u8 {
    if !is_object(value) {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::ErrorToStringTarget));
        return null_mut();
    }
    let name = field_text(error_field(value, ErrorField::Name), ErrorField::Name);
    if name.is_null() {
        return null_mut();
    }
    let message = field_text(error_field(value, ErrorField::Message), ErrorField::Message);
    if message.is_null() {
        return null_mut();
    }
    error_string(name, message)
}

/// ToString of `value`, the read of `field` (`None` after a raise), or its default text when
/// undefined. An object would convert through guest methods, which the runtime cannot call, so it
/// raises. Null after a raise.
fn field_text(value: Option<Json>, field: ErrorField) -> *mut u8 {
    let Some(value) = value else {
        return null_mut();
    };
    if value.is_null() {
        return crate::runtime::from_static(perry_rt_sys::StaticText::new(field.default_text()));
    }
    if let Some(text) = primitive_text(value) {
        return text;
    }
    if crate::json::tag(value) == perry_rt_sys::json::kind::SYMBOL {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot convert a Symbol value to a string");
    } else {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::ErrorText));
    }
    null_mut()
}

/// `error.name`: the constructor's name of an `Error` object (thrown values have none).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_name(exception: *mut u8) -> *mut u8 {
    match viewed(exception) {
        Some(view) => typed_text(view, b"name"),
        None => kind_name(exception),
    }
}

/// The name of the native error kind of `exception`; empty for another thrown value.
pub(crate) fn kind_name(exception: *mut u8) -> *mut u8 {
    let mut name = crate::runtime::Buffer::new();
    if let Some(stem) = perry_rt_sys::layout::exception::error_stem(kind(exception)) {
        name.extend_from_slice(stem.as_bytes());
        name.extend_from_slice(b"Error");
    }
    // SAFETY: a UTF-8 stem and suffix.
    unsafe { name.into_string() }
}

/// `error.message`: the message of an `Error`, the empty string for other thrown values.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_message(exception: *mut u8) -> *mut u8 {
    match viewed(exception) {
        Some(view) => typed_text(view, b"message"),
        None => crate::runtime::exception_message(exception),
    }
}

/// `error.cause`: the cause an `Error` was made with, `undefined` without one.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_cause(exception: *mut u8) -> Json {
    match viewed(exception) {
        Some(view) => read_data(view, b"cause").unwrap_or(null_mut()),
        // SAFETY: a live exception object; the cause of one made without is null.
        None => unsafe { (*exception.cast::<Exception>()).cause },
    }
}

/// The original boxed payload, including a symbol, or the dynamic view of a modified error.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_view(exception: *mut u8) -> Json {
    // SAFETY: compiled code passes a live exception. TAG_JSON retains the original node in owner.
    let thrown = unsafe { &*exception.cast::<Exception>() };
    if thrown.kind == THROWN_VALUE && thrown.tag == TAG_JSON {
        return thrown.owner;
    }
    viewed(exception).unwrap_or(null_mut())
}

/// `error.stack`, which a typed read reads from the error's dynamic view.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_exception_stack(exception: *mut u8) -> Json {
    read_data(std_json_from_exception(exception), b"stack").unwrap_or(null_mut())
}

/// The string property `key` of the error view `view` that a typed read expects; null after a
/// raise.
fn typed_text(view: Json, key: &[u8]) -> *mut u8 {
    let Some(value) = read_data(view, key) else {
        return null_mut();
    };
    if crate::json::tag(value) != perry_rt_sys::json::kind::STRING {
        perry_rt_sys::raise(
            crate::runtime::TYPE_ERROR,
            messages::text(Message::ErrorText),
        );
        return null_mut();
    }
    // A JSON string node is its string header.
    value
}

/// The stack of the error view `holder` when its `stack` is first read: Error.prototype.toString
/// of it, as Node formats the first line, without frames. Null after a raise.
pub(crate) fn format_stack(holder: Json) -> Json {
    // SAFETY: an error's `stack` member belongs to its view, which holds the error at 8, and the
    // import takes a live error.
    unsafe { crate::json::reflection::std_error_view_text(perry_rt_sys::json::pointer(holder, 8)) }
}
