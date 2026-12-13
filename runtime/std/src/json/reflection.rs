//! Exception cause nodes, native reference reflection, and dynamic JSON equality/display.
use super::symbols::std_symbol_description;
use super::*;
use crate::integers::{self, Integer};
use core::cmp::Ordering;
use core::ptr::null_mut;
use perry_rt_sys::static_text;
use perry_rt_sys::{
    json::{function, keys, kind::*},
    layout::{descriptor, exception::*},
    number::Number,
};

/// The value a thrown value other than an error boxes: a catch binding boxes primitive throws
/// as exceptions, and JS still observes the primitive.
pub(crate) fn thrown_value(exception: *mut u8) -> Option<Json> {
    unsafe {
        if word(exception, KIND as usize) != THROWN_VALUE {
            return None;
        }
        let bits = *exception.add(VALUE as usize).cast::<u64>();
        Some(match word(exception, TAG as usize) {
            TAG_UNDEFINED => null_mut(),
            TAG_NULL => new_node(NULL),
            TAG_BOOLEAN => scalar_node(BOOLEAN, bits as u32),
            TAG_NUMBER => std_json_from_number(f64::from_bits(bits)),
            TAG_BIGINT => scalar_node(BIGINT, bits as u32),
            // A string's header is its node.
            TAG_STRING | TAG_JSON => node(bits as u32),
            _ => return None,
        })
    }
}

pub(crate) fn std_json_from_exception(exception: *mut u8) -> Json {
    thrown_value(exception).unwrap_or_else(|| exception_view(exception))
}

/// A dynamic view of the error `exception`.
pub(crate) fn exception_view(exception: *mut u8) -> Json {
    scalar_node(EXCEPTION, address(exception))
}

perry_rt_sys::wasm_imports!("__perry_helper";
    /// [std_error_properties], which only an error's dynamic view reaches. Std calls it, and the
    /// error text entries, through imports because the linker can only cut a call between
    /// libraries: in a program where no error can become dynamic, each links to a trap.
    pub(super) fn std_error_view_properties(exception: *mut u8) -> Json => {
        std_error_properties(exception)
    };
    /// [crate::exception::std_error_text] behind an import, as [std_error_view_properties] is.
    pub(crate) fn std_error_view_text(exception: *mut u8) -> *mut u8 => {
        crate::exception::std_error_text(exception)
    };
);

/// The own properties of the error `exception`, which every dynamic view of it shares. The first
/// property operation on a view moves them from the error's struct.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_error_properties(exception: *mut u8) -> Json {
    // SAFETY: `exception` is a live exception object.
    let error = unsafe { &mut *exception.cast::<Exception>() };
    if error.properties.is_null() {
        // The reference map traces `properties`.
        error.properties = own_properties(error);
    }
    error.properties
}

/// The own properties of `error`, which no property operation reached yet, in Node's order: the
/// `stack` accessor, the message unless it has none, the cause if it has one, and the values a
/// `SuppressedError` wraps, all non-enumerable. From then on they are the error's only record
/// of these properties.
fn own_properties(error: &Exception) -> Json {
    let properties = new_node(OBJECT);
    let put = |key: &[u8], value, flags| {
        properties::put_member(properties, string_node(key), value, flags)
    };
    put(b"stack", null_mut(), properties::ERROR_STACK);
    if is(ERRORS & !DOM_EXCEPTIONS, error.kind) && error.tag == TAG_STRING {
        put(b"message", node(error.value as u32), 0);
    }
    if error.flags & HAS_CAUSE != 0 {
        put(b"cause", properties::materialized(error.cause), 0);
    }
    if error.kind == SUPPRESSED_ERROR {
        let exception = core::ptr::from_ref(error).cast_mut().cast();
        put(
            b"error",
            crate::exception::std_suppressed_error_plain(exception),
            0,
        );
        put(
            b"suppressed",
            crate::exception::std_suppressed_prior_plain(exception),
            0,
        );
    }
    properties
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_finite(value: Json) -> bool {
    json_number(value).is_some_and(|n| n.as_f64().is_finite())
}

/// `Number.isNaN`: a number that is NaN, without converting another value.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_nan(value: Json) -> bool {
    json_number(value).is_some_and(|n| n.as_f64().is_nan())
}

/// `Number.isSafeInteger`: an integer whose magnitude is at most 2^53 - 1.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_safe_integer(value: Json) -> bool {
    std_json_is_integer(value)
        && json_number(value).is_some_and(|n| libm::fabs(n.as_f64()) <= 9_007_199_254_740_991.0)
}

/// `Error.isError`: a native error, which an error's dynamic view is.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_error(value: Json) -> bool {
    tag(value) == EXCEPTION
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_object(value: Json) -> Json {
    if is_object(value) {
        return value;
    }
    let object = new_node(OBJECT);
    if tag(value) == STRING {
        let len = scalars_length(string_bytes(value));
        for i in 0..len {
            properties::put_member(
                object,
                index_text(i),
                std_json_index(value, f64::from(i)),
                member::ENUMERABLE | member::READ_ONLY | member::PERMANENT,
            );
        }
        properties::put_member(
            object,
            keys::LENGTH.node(),
            std_json_from_number(f64::from(len)),
            member::READ_ONLY | member::PERMANENT,
        );
    }
    object
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_bytes_new(value: Json, offset: Json, length: Json) -> *mut u8 {
    use crate::bytes::*;
    unsafe {
        if let Some(schema) =
            view::native_schema(value, &[descriptor::JSON_BYTES, descriptor::JSON_BUFFER])
        {
            let origin = pointer(value, 8);
            return if word(schema, 0) == descriptor::JSON_BYTES {
                std_bytes_copy(origin)
            } else {
                let start = if offset.is_null() {
                    0.0
                } else {
                    std_json_to_number(offset)
                };
                let len = if length.is_null() {
                    f64::from_bits(crate::runtime::UNDEFINED_BITS)
                } else {
                    std_json_to_number(length)
                };
                std_data_view_new(origin.cast(), start, len)
            };
        }
        if is_object(value) {
            array_like_bytes(value)
        } else {
            std_bytes_new(std_json_to_number(value))
        }
    }
}

/// The elements of an array-like object, converted as typed array elements.
fn array_like_bytes(value: Json) -> *mut u8 {
    use crate::bytes::*;
    let result = std_bytes_new(view::to_length(value) as f64);
    for i in 0..std_bytes_length(result) as u32 {
        let Some(element) = to_number(std_json_index(value, f64::from(i))) else {
            return result;
        };
        std_bytes_set(result, f64::from(i), element);
    }
    result
}

/// The Date behind the receiver of a `Date.prototype` method called as a value; null after a
/// raise.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_date(value: Json) -> *mut u8 {
    match view::native_schema(value, &[descriptor::JSON_DATE]) {
        Some(_) => unsafe { pointer(value, 8) },
        None => {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::NotDate));
            null_mut()
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_view(value: Json) -> bool {
    view::native_schema(
        value,
        &[
            descriptor::JSON_BYTES,
            descriptor::JSON_INT32_ARRAY,
            descriptor::JSON_DATA_VIEW,
        ],
    )
    .is_some()
}

/// `util.types.isUint8Array`: the brand of a byte view, whatever its prototype.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_bytes(value: Json) -> bool {
    view::native_schema(value, &[descriptor::JSON_BYTES]).is_some()
}

/// `new Error(message, options)` and the other native error constructors, by `class` name.
///
/// # Safety
/// `class` is a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_new_error(
    message: Json,
    options: Json,
    class: *mut u8,
) -> Json {
    let Some(kind) = properties::error_kind(unsafe { crate::runtime::bytes(class) }) else {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Unknown error class");
        return null_mut();
    };
    let text = if message.is_null() {
        message
    } else {
        let text = symbols::symbol_text(message);
        if text.is_null() {
            return text;
        }
        text
    };
    let error = crate::runtime::error(kind, text);
    crate::exception::std_exception_cause_from(error, options);
    std_json_from_exception(error)
}

use perry_rt_sys::collections::{IteratorView, STRING_ITERATOR};

fn boxed_iterator(iter: Json) -> Option<IteratorView> {
    (tag(iter) == ITERATOR)
        .then(|| unsafe { word(iter, 4) })
        .and_then(IteratorView::from_descriptor)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iter_new(source: Json, kind: u32) -> Json {
    let iter = new_node(ITERATOR);
    unsafe {
        set_word(iter, 4, kind);
        set_word(iter, 8, address(source));
        set_word(iter, 16, address(object::new_object(null_mut())));
    }
    iter
}

fn iter_result(value: Json, done: bool, done_key: Json) -> Json {
    let result = new_node(OBJECT);
    properties::put_member(result, keys::VALUE.node(), value, member::ENUMERABLE);
    properties::put_member(result, done_key, object::boolean(done), member::ENUMERABLE);
    result
}

/// Advance a built-in String iterator.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iter_next(iter: Json, done_key: Json) -> Json {
    if tag(iter) != ITERATOR || unsafe { word(iter, 4) } != STRING_ITERATOR {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Expected an object");
        return null_mut();
    }
    let source = unsafe { pointer(iter, 8) };
    let index = unsafe { word(iter, 12) };
    let (value, done) = if source.is_null() {
        (null_mut(), true)
    } else {
        let bytes = string_bytes(source);
        let pos = index as usize;
        if pos >= bytes.len() {
            unsafe { set_word(iter, 8, 0) };
            (null_mut(), true)
        } else {
            let lead = bytes[pos];
            let step = if lead < 0x80 {
                1
            } else if lead < 0xE0 {
                2
            } else if lead < 0xF0 {
                3
            } else {
                4
            };
            unsafe { set_word(iter, 12, index + step as u32) };
            (string_node(&bytes[pos..pos + step]), false)
        }
    };
    iter_result(value, done, done_key)
}

/// Validate an array/typed-array iterator and return its source (or null once exhausted).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iter_begin(iter: Json) -> Json {
    if let Some(cursor) = view::ArrayCursor::of(iter) {
        return cursor.source();
    }
    if !matches!(boxed_iterator(iter), Some(IteratorView::Array(_))) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Expected an object");
        return null_mut();
    }
    unsafe { pointer(iter, 8) }
}

/// Advance an array/typed-array iterator against `len`: returns `index * 4 + projection`, or `-1.0`
/// once exhausted (clearing the iterator's source).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iter_advance(iter: Json, len: f64) -> f64 {
    if let Some(cursor) = view::ArrayCursor::of(iter) {
        return cursor.advance(len);
    }
    let Some(IteratorView::Array(method)) = boxed_iterator(iter) else {
        return -1.0;
    };
    let source = unsafe { pointer(iter, 8) };
    let index = unsafe { word(iter, 12) };
    if source.is_null() || len < 0.0 || f64::from(index) >= len {
        unsafe { set_word(iter, 8, 0) };
        return -1.0;
    }
    unsafe { set_word(iter, 12, index + 1) };
    method.position(f64::from(index))
}

/// Advance a built-in Map or Set iterator.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_collection_iter_next(iter: Json, done_key: Json) -> Json {
    if let Some(item) = view::collections::advance_cursor(iter) {
        return iter_result(item.unwrap_or(null_mut()), item.is_none(), done_key);
    }
    let Some(IteratorView::Collection(view)) = boxed_iterator(iter) else {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Expected an object");
        return null_mut();
    };
    let source = unsafe { pointer(iter, 8) };
    let index = unsafe { word(iter, 12) };
    let (value, done) = if source.is_null() {
        (null_mut(), true)
    } else {
        match view::collections::next(source, f64::from(index), Some(view)) {
            Some((_, seq, item)) => {
                unsafe { set_word(iter, 12, seq as u32 + 1) };
                (item, false)
            }
            None => {
                unsafe { set_word(iter, 8, 0) };
                (null_mut(), true)
            }
        }
    };
    iter_result(value, done, done_key)
}

/// Static metadata table `[length: u32, name_string_addr: u32]` indexed by `function::INDEX`,
/// installed once at module init when `name` or `length` can be observed.
static FUNCTION_META: core::sync::atomic::AtomicPtr<u32> =
    core::sync::atomic::AtomicPtr::new(null_mut());
/// The module's interned `"name"` atom when `name` can be observed, else null.
static NAME_KEY: core::sync::atomic::AtomicPtr<u8> = core::sync::atomic::AtomicPtr::new(null_mut());

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_install_function_meta(table: *mut u32, name_key: Json) {
    FUNCTION_META.store(table, core::sync::atomic::Ordering::Relaxed);
    NAME_KEY.store(name_key, core::sync::atomic::Ordering::Relaxed);
}

/// Set the `name` property of a computed-key method/accessor (`prefix`: 0 = method, 1 = get, 2 = set).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_set_function_name(func: Json, key: Json, prefix: u32) {
    let name_key = NAME_KEY.load(core::sync::atomic::Ordering::Relaxed);
    if tag(func) != FUNCTION || name_key.is_null() {
        return;
    }
    let props = function_properties(func, null_mut());
    if let Some(member) = properties::own(props, unsafe { properties::Name::of(name_key) }) {
        let current = properties::Entry::member(props, member).data();
        if tag(current) != STRING || !string_bytes(current).is_empty() {
            return;
        }
    }
    let mut text = crate::runtime::Buffer::new();
    if prefix == 1 || prefix == 2 {
        text.extend_from_slice(if prefix == 1 { b"get" } else { b"set" });
        text.push(b' ');
    }
    if tag(key) == SYMBOL {
        let desc = std_symbol_description(key);
        if !desc.is_null() {
            text.push(b'[');
            text.extend_from_slice(unsafe { crate::runtime::bytes(desc) });
            text.push(b']');
        }
    } else {
        let key_str = unsafe { properties::std_json_property_key(key) };
        if tag(key_str) == STRING {
            text.extend_from_slice(string_bytes(key_str));
        }
    }
    let name_node = unsafe { text.into_string() };
    properties::put_member(props, name_key, name_node, member::READ_ONLY);
}

/// A function object of `kind`: 0 a function that is no constructor, 1 a constructor, 2 a
/// class whose prototype is `shared`, 3 a generator function, which is no constructor and
/// whose own properties are `shared` ([properties::std_json_generator_properties]),
/// [function::BUILTIN_CONSTRUCTOR], and from [function::BUILTIN_CALL] on a built-in
/// constructor with an arm of its own for a call.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_closure(index: u32, env: Json, kind: u32, shared: Json) -> Json {
    let value = new_node(FUNCTION);
    unsafe {
        set_word(value, function::INDEX, index);
        set_word(value, function::ENVIRONMENT, address(env));
        if kind == 3 {
            set_word(value, function::PROPERTIES, address(shared));
        } else {
            set_word(value, function::CONSTRUCTIBLE, kind);
        }
    }
    if kind == 2 {
        function_properties(value, shared);
    }
    value
}

pub(super) fn function_properties(value: Json, prototype: Json) -> Json {
    unsafe {
        let existing = pointer(value, function::PROPERTIES);
        if !existing.is_null() {
            return existing;
        }
        let object = own_function_properties(word(value, function::INDEX));
        set_word(value, function::PROPERTIES, address(object));
        let kind = word(value, function::CONSTRUCTIBLE);
        if kind != 0 {
            let proto = if prototype.is_null() {
                new_node(OBJECT)
            } else {
                prototype
            };
            // A class's `prototype` is read-only.
            let fixed = if kind == 2 { member::READ_ONLY } else { 0 };
            properties::put_member(
                object,
                keys::PROTOTYPE.node(),
                proto,
                fixed | member::PERMANENT,
            );
            properties::put_member(proto, keys::CONSTRUCTOR.node(), value, 0);
        }
        object
    }
}

/// A new object with the `length` and `name` of the function object at `index` where the
/// program reads them, for `u32::MAX` without them.
pub(super) fn own_function_properties(index: u32) -> Json {
    let object = new_node(OBJECT);
    let meta = FUNCTION_META.load(core::sync::atomic::Ordering::Relaxed);
    if meta.is_null() || index == u32::MAX {
        return object;
    }
    // SAFETY: the table holds a length and a name for every function object's index.
    let entry = unsafe { meta.add(index as usize * 2) };
    let length = std_json_from_number(f64::from(unsafe { *entry }));
    let key = NAME_KEY.load(core::sync::atomic::Ordering::Relaxed);
    for (k, v) in [
        (keys::LENGTH.node(), length),
        (key, unsafe { node(*entry.add(1)) }),
    ] {
        if !k.is_null() {
            properties::put_member(object, k, v, member::READ_ONLY);
        }
    }
    object
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_function_target(value: Json) -> Json {
    // SAFETY: a bound function keeps its ultimate target in the traced layout slot.
    if tag(value) == FUNCTION && unsafe { word(value, function::INDEX) } == function::BOUND {
        unsafe { pointer(value, function::ARCHETYPE) }
    } else {
        value
    }
}

fn bound_arguments(value: Json) -> Option<impl ExactSizeIterator<Item = Json>> {
    (value != std_json_function_target(value)).then(|| {
        // SAFETY: only a bound function has a different target. Its traced
        // environment is the immutable argument array passed to bind.
        arguments(unsafe { &*pointer(value, function::ENVIRONMENT).cast() })
    })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_function_receiver(
    value: Json,
    receiver: Json,
    construct: bool,
) -> Json {
    if !construct && let Some(mut prior) = bound_arguments(value) {
        return prior.next().unwrap_or(null_mut());
    }
    receiver
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_function_arguments(value: Json, items: Json) -> Json {
    if let Some(prior) = bound_arguments(value)
        && prior.len() > 1
    {
        // SAFETY: the dispatcher supplies a packed array of live arguments.
        return perry_rt_sys::array(prior.skip(1).chain(arguments(unsafe { &*items.cast() })));
    }
    items
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_bind(
    value: Json,
    items: Json,
    prototype: Json,
    length: f64,
    name: Json,
) -> Json {
    let target = std_json_function_target(value);
    // Rebinding keeps the original receiver, even when it was omitted.
    let packed = if let Some(mut prior) = bound_arguments(value) {
        let receiver = prior.next().unwrap_or(null_mut());
        // SAFETY: bind passes its private packed rest array.
        let extra = arguments(unsafe { &*items.cast() });
        perry_rt_sys::array(core::iter::once(receiver).chain(prior).chain(extra.skip(1)))
    } else {
        items
    };
    let properties = object::new_object(prototype);
    properties::put_member(
        properties,
        keys::LENGTH.node(),
        std_json_from_number(length),
        member::READ_ONLY,
    );
    properties::put_member(properties, string_node(b"name"), name, member::READ_ONLY);
    let bound = std_json_closure(function::BOUND, packed, 0, null_mut());
    // SAFETY: bind has checked that its receiver is callable. No constructor
    // prototype is created for the bound function itself.
    unsafe {
        set_word(bound, function::PROPERTIES, address(properties));
        set_word(bound, function::ARCHETYPE, address(target));
        set_word(
            bound,
            function::CONSTRUCTIBLE,
            word(target, function::CONSTRUCTIBLE),
        );
    }
    bound
}

/// IsConstructor: whether `value` is a function object that `new` calls.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_constructor(value: Json) -> bool {
    tag(value) == FUNCTION && unsafe { word(value, function::CONSTRUCTIBLE) != 0 }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_construct_receiver(callee: Json) -> Json {
    let callee = std_json_function_target(callee);
    if !std_json_is_constructor(callee) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "value is not a constructor");
        return null_mut();
    }
    let properties = properties::storage(callee);
    let prototype = object_member(properties, b"prototype");
    let prototype = std_json_construct_result(prototype, null_mut());
    // SAFETY: a function's archetype is null or a shared layout, and the prototype an object.
    unsafe { object::building(pointer(callee, function::ARCHETYPE), prototype) }
}

/// After the outermost constructor of `new callee` returned: the receiver's layout, shared,
/// becomes the archetype the next instance follows.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_construct_finish(callee: Json, receiver: Json) {
    let callee = std_json_function_target(callee);
    if tag(callee) == FUNCTION && tag(receiver) == OBJECT {
        // SAFETY: a live object begun by `std_json_construct_receiver` and a live function.
        unsafe {
            let archetype = object::finish(receiver);
            set_word(callee, function::ARCHETYPE, address(archetype));
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_construct_result(result: *mut u8, receiver: *mut u8) -> *mut u8 {
    if super::is_object(result) {
        result
    } else {
        receiver
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_function_index(value: Json, construct: bool) -> f64 {
    if tag(value) != FUNCTION {
        perry_rt_sys::raise_static!(TYPE_ERROR, "callee is not a function");
        return 0.0;
    }
    let kind = unsafe { word(value, function::CONSTRUCTIBLE) };
    if construct && kind == 0 {
        perry_rt_sys::raise_static!(TYPE_ERROR, "value is not a constructor");
    }
    if !construct && kind == 2 {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Class constructor requires new");
    }
    if !construct && kind >= function::BUILTIN_CALL {
        return f64::from(kind - function::BUILTIN_CALL);
    }
    f64::from(unsafe { word(value, function::INDEX) })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_number_same_value(left: f64, right: f64, signed_zero: bool) -> bool {
    Number::Float(left).same_value(Number::Float(right), signed_zero)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_same_value(left: Json, right: Json, signed_zero: bool) -> bool {
    if let (Some(a), Some(b)) = (json_number(left), json_number(right)) {
        a.same_value(b, signed_zero)
    } else {
        std_json_strict_equal(left, right) != 0
    }
}

fn bigint(value: Json) -> Option<&'static Integer> {
    (tag(value) == BIGINT).then(|| unsafe { &*pointer(value, 8).cast() })
}

/// ToPrimitive of `value` through the built-in methods, with the string hint when `string`: a
/// Date under the number hint is its time value, another object its [builtin_string].
fn primitive(value: Json, string: bool) -> Json {
    if !is_object(value) {
        return value;
    }
    match view::date_time(value) {
        Some(time) if !string => std_json_from_number(time),
        _ => builtin_string(value),
    }
}

/// ToString of an object through its built-in `toString`: an array or byte view joins its
/// elements. Null after a raise.
#[inline(always)]
pub(super) fn builtin_string_with(value: Json, inherited: bool) -> *mut u8 {
    let mut text = perry_rt_sys::StringBuffer::default();
    if view::element_text(&mut text, value, null_mut(), inherited) {
        text.into_string()
    } else {
        null_mut()
    }
}

pub(super) fn builtin_string(value: Json) -> *mut u8 {
    builtin_string_with(value, true)
}

/// ToString of a symbol, which raises, or of an object other than an array or byte view
/// through its built-in `toString`: an error is its name and message, and a plain object is
/// `[object Object]`. A null-prototype object has no conversion method, and the other classes'
/// methods are missing here, so both raise. Null after a raise.
#[inline(always)]
pub(super) fn object_string(value: Json, check_proto: bool) -> *mut u8 {
    match tag(value) {
        SYMBOL => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot convert a Symbol value to a string");
            null_mut()
        }
        // SAFETY: an error view holds its error at 8, and the import takes a live error.
        EXCEPTION => unsafe { std_error_view_text(pointer(value, 8)) },
        _ if properties::has_null_prototype(value) => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot convert object to primitive value");
            null_mut()
        }
        _ => properties::object_to_string(value, check_proto),
    }
}

/// A binary arithmetic operator on two values; `integer` applies it to two BigInts.
fn arithmetic(
    left: Json,
    right: Json,
    float: impl Fn(f64, f64) -> f64,
    concat: bool,
    integer: impl Fn(&Integer, &Integer) -> Json,
) -> *mut u8 {
    // `+` converts with the default hint, which for a Date is the string hint.
    let (left, right) = (primitive(left, concat), primitive(right, concat));
    if concat && [left, right].into_iter().any(|v| tag(v) == STRING) {
        let mut result = perry_rt_sys::StringBuffer::default();
        for operand in [left, right] {
            let text = std_json_display(operand);
            if text.is_null() {
                return text;
            }
            unsafe { result.append(text) };
        }
        return result.into_string();
    }
    match (bigint(left), bigint(right)) {
        (Some(a), Some(b)) => integer(a, b),
        (None, None) => unsafe {
            std_json_from_number(float(std_json_to_number(left), std_json_to_number(right)))
        },
        _ => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot mix BigInt and other types");
            null_mut()
        }
    }
}

/// Each operator has a variant for programs without BigInt values (see [std_json_order_numeric]).
macro_rules! arithmetic {
    ($($name:ident, $numeric:ident, $float:expr, $integer:path, $concat:expr;)*) => {$(
        #[unsafe(no_mangle)]
        pub(crate) extern "C" fn $name(left: Json, right: Json) -> *mut u8 {
            arithmetic(left, right, $float, $concat, |a, b| {
                scalar_node(BIGINT, $integer(a, b) as u32)
            })
        }

        #[unsafe(no_mangle)]
        pub(crate) extern "C" fn $numeric(left: Json, right: Json) -> *mut u8 {
            arithmetic(left, right, $float, $concat, |_, _| unreachable!("a BigInt operand"))
        }
    )*};
}
arithmetic! {
    std_json_add, std_json_add_numeric, |a, b| a + b, integers::std_bigint_add, true;
    std_json_sub, std_json_sub_numeric, |a, b| a - b, integers::std_bigint_sub, false;
    std_json_mul, std_json_mul_numeric, |a, b| a * b, integers::std_bigint_mul, false;
    std_json_div, std_json_div_numeric, |a, b| a / b, integers::std_bigint_div, false;
    std_json_rem, std_json_rem_numeric, |a, b| a % b, integers::std_bigint_rem, false;
    std_json_pow, std_json_pow_numeric, |base, exponent| crate::math::pow(base, exponent), integers::std_bigint_pow, false;
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_integer(value: Json) -> bool {
    json_number(value).is_some_and(|n| {
        let n = n.as_f64();
        n.is_finite() && libm::trunc(n) == n
    })
}

/// The BigInt that `value`, which a `typeof` guard proves to be one, holds.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_bigint(value: Json) -> *const crate::integers::Integer {
    if let Some(integer) = bigint(value) {
        return integer;
    }
    match tag(value) {
        STRING => {
            if let Some(integer) = integers::parse(string_bytes(value)) {
                return integer;
            }
            perry_rt_sys::raise_static!(crate::runtime::SYNTAX_ERROR, "Invalid BigInt string");
            return core::ptr::null();
        }
        NUMBER | BOOLEAN | INT64 | UINT64 => {
            return crate::integers::std_bigint_from_number(unsafe { std_json_to_number(value) });
        }
        _ => {}
    }
    perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot convert value to BigInt");
    core::ptr::null()
}

/// IsLessThan of two values after ToPrimitive with the number hint: -1, 0 or 1, or NaN when
/// they are unordered. `integer` compares a BigInt with the other primitive.
fn order(left: Json, right: Json, integer: impl Fn(&Integer, Json) -> Option<Ordering>) -> f64 {
    let (left, right) = (primitive(left, false), primitive(right, false));
    let order = if let Some(a) = bigint(left) {
        integer(a, right)
    } else if let Some(b) = bigint(right) {
        integer(b, left).map(Ordering::reverse)
    } else if tag(left) == STRING && tag(right) == STRING {
        Some(unsafe { perry_rt_sys::string_order(left, right) })
    } else {
        order_number(left).order(order_number(right))
    };
    order.map_or(f64::NAN, |ord| f64::from(ord as i8))
}

fn order_number(value: Json) -> Number {
    json_number(value).unwrap_or_else(|| Number::Float(unsafe { std_json_to_number(value) }))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_order(left: Json, right: Json) -> f64 {
    order(left, right, |integer, other| {
        if let Some(b) = bigint(other) {
            Some(integers::std_bigint_compare(integer, b).cmp(&0))
        } else if tag(other) == STRING {
            integers::parse(string_bytes(other))
                .map(|b| integers::std_bigint_compare(integer, b).cmp(&0))
        } else {
            integers::compare_number(integer, order_number(other))
        }
    })
}

/// [std_json_order] without BigInt support. The compiler imports it in place of
/// [std_json_order] when the program neither boxes nor throws a BigInt, so no JSON value is
/// one; the same holds for the `_numeric` arithmetic operators.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_order_numeric(left: Json, right: Json) -> f64 {
    order(left, right, |_, _| unreachable!("a BigInt operand"))
}

/// Strict equality preserves scalar values and identity of live cause references.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_strict_equal(left: Json, right: Json) -> u32 {
    if tag(left) == UNDEFINED || tag(right) == UNDEFINED {
        return u32::from(tag(left) == tag(right));
    }
    if let (Some(left), Some(right)) = (json_number(left), json_number(right)) {
        return u32::from(left.order(right) == Some(Ordering::Equal));
    }
    unsafe {
        let (left_kind, right_kind) = (word(left, 0), word(right, 0));
        if is_object(left) && is_object(right) || left_kind == SYMBOL && right_kind == SYMBOL {
            return u32::from(identity(left) == identity(right));
        }
        if left_kind != right_kind {
            return 0;
        }
        u32::from(match left_kind {
            NULL => true,
            BOOLEAN => word(left, 8) == word(right, 8),
            STRING => perry_rt_sys::string_order(left, right).is_eq(),
            BIGINT => {
                crate::integers::std_bigint_compare(
                    &*pointer(left, 8).cast(),
                    &*pointer(right, 8).cast(),
                ) == 0
            }
            _ => left == right,
        })
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_exception(value: Json) -> *mut u8 {
    if value.is_null() {
        return perry_rt_sys::exception_value(TAG_UNDEFINED, 0);
    }
    let (tag, bits) = unsafe {
        match word(value, 0) {
            EXCEPTION => return pointer(value, 8),
            NULL => (TAG_NULL, 0),
            BOOLEAN => (TAG_BOOLEAN, word(value, 8) as u64),
            NUMBER => {
                // SAFETY: this node holds a numeric payload.
                (TAG_NUMBER, *value.add(8).cast::<u64>())
            }
            STRING => (TAG_STRING, std_json_to_string(value) as usize as u64),
            BIGINT => (TAG_BIGINT, u64::from(word(value, 8))),
            _ => (TAG_JSON, value as usize as u64),
        }
    };
    perry_rt_sys::exception_value(tag, bits)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_exception_is(value: Json, statuses: u32) -> u32 {
    unsafe {
        if tag(value) != EXCEPTION {
            return 0;
        }
        u32::from(is(statuses, word(pointer(value, 8), 0)))
    }
}

/// ECMAScript ToString of a dynamic value; an object converts through its built-in methods.
#[inline(always)]
pub(super) fn json_display(value: Json, inherited: bool) -> *mut u8 {
    primitive_text(value).unwrap_or_else(|| builtin_string_with(value, inherited))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_display(value: Json) -> *mut u8 {
    json_display(value, true)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_display_plain(value: Json) -> *mut u8 {
    json_display(value, false)
}

/// `String(value)`, given `primitive`, ToPrimitive of `value` with the string hint: the
/// descriptive string of a symbol, otherwise ToString of `primitive`.
#[inline(always)]
fn json_string(value: Json, display: impl FnOnce() -> *mut u8) -> *mut u8 {
    if tag(value) != SYMBOL {
        return display();
    }
    unsafe { symbol_descriptive(value).into_string() }
}

/// The descriptive string of `symbol`: `Symbol(description)`.
pub(super) fn symbol_descriptive(symbol: Json) -> crate::runtime::Buffer {
    let mut text = crate::runtime::Buffer::new();
    text.extend_from_slice(b"Symbol(");
    let description = std_symbol_description(symbol);
    if !description.is_null() {
        text.extend_from_slice(unsafe { crate::runtime::bytes(description) });
    }
    text.push(b')');
    text
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_string(value: Json, primitive: Json) -> *mut u8 {
    json_string(value, || json_display(primitive, true))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_string_plain(value: Json, primitive: Json) -> *mut u8 {
    json_string(value, || json_display(primitive, false))
}

/// ToString after a guest ToPrimitive call has returned a primitive.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_primitive_display(value: Json) -> *mut u8 {
    primitive_text(value).unwrap_or_else(|| {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot convert a Symbol value to a string");
        null_mut()
    })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_primitive_string(value: Json, primitive: Json) -> *mut u8 {
    json_string(value, || std_json_primitive_display(primitive))
}

/// ToString of a primitive other than a symbol; `None` for a symbol or an object.
pub(crate) fn primitive_text(value: Json) -> Option<*mut u8> {
    if let Some(number) = json_number(value) {
        let (tag, bits) = number.into_numeric();
        return Some(crate::number::std_number_to_string(tag, bits));
    }
    unsafe {
        Some(match tag(value) {
            UNDEFINED | ABSENT => from_static(static_text!("undefined")),
            NULL => from_static(static_text!("null")),
            BOOLEAN => from_static(if word(value, 8) == 0 {
                static_text!("false")
            } else {
                static_text!("true")
            }),
            STRING => std_json_to_string(value),
            BIGINT => crate::integers::std_bigint_display(&*pointer(value, 8).cast()),
            _ => return None,
        })
    }
}

#[unsafe(export_name = "std_json_box")]
pub(super) extern "C" fn box_slot(bits: u64, tag: i32, desc: *mut u8) -> Json {
    let flags = address(desc) & descriptor::ABSENCE_MASK;
    let desc = node(address(desc) & descriptor::SCHEMA_MASK as u32);
    unsafe {
        let kind = word(desc, 0);
        if kind == descriptor::JSON_NUMERIC {
            use perry_rt_sys::layout::numeric::Tag;
            return match Tag::try_from(tag) {
                Ok(Tag::Null) => new_node(NULL),
                Ok(Tag::Undefined | Tag::Omitted) | Err(_) => null_mut(),
                Ok(tag) => super::numeric_node(Number::from_numeric(tag, bits)),
            };
        }
        if flags != 0
            && let Some(absent) = descriptor::Absent::decode(kind, bits)
            && absent.allowed(flags)
        {
            return match absent {
                descriptor::Absent::Null => new_node(NULL),
                descriptor::Absent::Undefined | descriptor::Absent::Omitted => null_mut(),
            };
        }
        match kind {
            descriptor::NUMBER => std_json_from_number(f64::from_bits(bits)),
            descriptor::BOOLEAN => scalar_node(BOOLEAN, bits as u32),
            descriptor::SIGNED_INT | descriptor::UNSIGNED_INT => {
                let shift = 64 - word(desc, 4);
                if kind == descriptor::SIGNED_INT {
                    numeric_node(Number::Signed(((bits << shift) as i64) >> shift))
                } else {
                    numeric_node(Number::Unsigned((bits << shift) >> shift))
                }
            }
            descriptor::STRING => node(bits as u32),
            descriptor::JSON_READ_RESULT => {
                let read = &mut *node(bits as u32).cast::<perry_rt_sys::ReadResult>();
                if read.boxed.is_null() {
                    let value = if read.value.is_null() {
                        null_mut()
                    } else {
                        native_view(address(read.value), word(desc, 4))
                    };
                    read.boxed = object::literal([
                        (keys::VALUE.node(), value),
                        (keys::DONE.node(), object::boolean(read.done != 0)),
                    ]);
                }
                read.boxed
            }
            descriptor::RECORD
            | descriptor::JSON_TUPLE
            | descriptor::ARRAY
            | descriptor::JSON_DICTIONARY
            | descriptor::JSON_VARIANT
            | descriptor::JSON_MAP..=descriptor::JSON_PROMISE
            | descriptor::JSON_DATE => native_view(bits as u32, address(desc)),
            descriptor::JSON_VALUE => node(bits as u32),
            descriptor::JSON_BIGINT => scalar_node(BIGINT, bits as u32),
            descriptor::JSON_VALUE_UNION => {
                let value = node(bits as u32);
                view::variant_case(value, desc).map_or(null_mut(), |case| {
                    box_slot(*value.add(8).cast::<u64>(), 0, pointer(case, 4))
                })
            }
            descriptor::EXCEPTION => std_json_from_exception(node(bits as u32)),
            _ => null_mut(),
        }
    }
}
