//! JSON values (`JSON.parse`) and the writer behind typed `JSON.stringify`.
//!
//! Objects keep their members in an archetype layout plus their own slots, and arrays their
//! elements, in property order (see `perry_rt_sys::json::object`).
mod properties;
use perry_rt_sys::json::{member, object};
use properties::{Entry, Key, data};
mod order;
pub(crate) mod reflection;
mod replacer;
mod view;
mod writer;

use perry_rt_sys::{number::Number, static_text};
pub(crate) use reflection::std_json_display;

use crate::runtime::{TYPE_ERROR, adopt, from_static, raise, scalars_length};

use perry_rt_sys::json::{
    MEMBER_COUNT, address, array_index, function, kind::*, new_node, node, pointer, set_word, word,
};
use perry_rt_sys::layout::descriptor;

/// A guest graph node. A null pointer represents JavaScript `undefined`.
type Json = *mut u8;

fn tag(value: *mut u8) -> u32 {
    if value.is_null() {
        UNDEFINED
    } else {
        unsafe { word(value, 0) }
    }
}

pub(crate) fn identity(value: Json) -> Json {
    match tag(value) {
        VIEW | EXCEPTION | SYMBOL => unsafe { pointer(value, 8) },
        _ => value,
    }
}

pub(crate) fn is_object(value: *mut u8) -> bool {
    matches!(tag(value), OBJECT | ARRAY | FUNCTION | VIEW | EXCEPTION)
}

/// Graph nodes carry the same three numeric representations as generated code.
fn json_number(value: *mut u8) -> Option<Number> {
    let tag = match tag(value) {
        NUMBER => perry_rt_sys::layout::numeric::Tag::Float,
        INT64 => perry_rt_sys::layout::numeric::Tag::Signed,
        UINT64 => perry_rt_sys::layout::numeric::Tag::Unsigned,
        _ => return None,
    };
    // Numeric node tags guarantee an initialized 64-bit payload at offset 8.
    Some(Number::from_numeric(tag, unsafe {
        value.add(8).cast::<u64>().read()
    }))
}

fn numeric_node(number: Number) -> *mut u8 {
    if let Number::Float(value) = number
        && let Some(node) = object::small_integer(value)
    {
        return node;
    }
    let kind = match number {
        Number::Float(_) => NUMBER,
        Number::Signed(_) => INT64,
        Number::Unsigned(_) => UINT64,
    };
    let node = new_node(kind);
    unsafe {
        node.add(8).cast::<u64>().write(number.into_numeric().1);
    }
    node
}

fn json_integer<T: TryFrom<i64> + TryFrom<u64> + Default>(value: Json) -> T {
    json_number(value)
        .and_then(|value| match value {
            Number::Signed(value) => T::try_from(value).ok(),
            Number::Unsigned(value) => T::try_from(value).ok(),
            Number::Float(value)
                if value.abs() <= (1u64 << 53) as f64 && (value as i64) as f64 == value =>
            {
                T::try_from(value as i64).ok()
            }
            Number::Float(_) => None,
        })
        .unwrap_or_else(|| {
            perry_rt_sys::raise_static!(
                TYPE_ERROR,
                "JSON value does not match the declared schema"
            );
            T::default()
        })
}

/// A string node retaining its immutable UTF-8 payload through the exact pointer map.
fn string_node(bytes: &[u8]) -> *mut u8 {
    string_node_counted(bytes, scalars_length(bytes))
}

fn string_node_counted(bytes: &[u8], scalars: u32) -> *mut u8 {
    let node = new_node(STRING);
    unsafe {
        set_word(node, 8, bytes.as_ptr() as usize as u32);
        set_word(node, 12, bytes.len() as u32);
        set_word(node, 16, scalars);
    }
    node
}

fn string_bytes(node: *mut u8) -> &'static [u8] {
    // SAFETY: string nodes hold a data address and byte length.
    unsafe { core::slice::from_raw_parts(self::pointer(node, 8), word(node, 12) as usize) }
}

/// Reading a property of `undefined` or `null` throws, as in ECMAScript.
fn checked(value: *mut u8) -> bool {
    if matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot read properties of undefined or null");
        return false;
    }
    true
}

/// `value[name]` for the typed decoder: the member, or `undefined`.
///
/// # Safety
/// `name` must be a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_member(value: *mut u8, name: *mut u8) -> *mut u8 {
    properties::read(
        value,
        Key::String(unsafe { crate::runtime::bytes(name) }).into(),
        false,
    )
}

fn builtin_property(value: *mut u8, name: &[u8]) -> Option<*mut u8> {
    unsafe {
        Some(match word(value, 0) {
            VIEW => return view::property(value, name),
            EXCEPTION => {
                let error = pointer(value, 8);
                match name {
                    b"name" => std_json_from_string(crate::exception::std_exception_name(error)),
                    b"message" => std_json_from_string(crate::runtime::exception_message(error)),
                    b"error" => crate::exception::std_suppressed_error(error),
                    b"suppressed" => crate::exception::std_suppressed_prior(error),
                    b"cause" => *error
                        .add(crate::runtime::layout::exception::CAUSE as usize)
                        .cast(),
                    _ => return None,
                }
            }
            ARRAY if name == b"length" => {
                std_json_from_number(f64::from(word(value, MEMBER_COUNT)))
            }
            ARRAY => {
                let index = array_index(name)?;
                if index >= object::length(value) {
                    return None;
                }
                let element = object::element(value, index);
                if tag(element) == ABSENT {
                    return None;
                }
                element
            }
            STRING if name == b"length" => {
                std_json_from_number(f64::from(scalars_length(string_bytes(value))))
            }
            STRING => {
                let bytes = string_bytes(value);
                let (start, scalar) = core::str::from_utf8_unchecked(bytes)
                    .char_indices()
                    .nth(array_index(name)? as usize)?;
                string_node(&bytes[start..start + scalar.len_utf8()])
            }
            _ => return None,
        })
    }
}

/// The members of a property object, in property order; none for null.
fn members(object: Json) -> impl Iterator<Item = Entry> {
    let count = if object.is_null() {
        0
    } else {
        unsafe { word(object, MEMBER_COUNT) }
    };
    unsafe { object::members(object) }
        .take(count as usize)
        .map(move |member| Entry::Member(object, member))
}

/// The own member named `name` of a property object.
fn member_entry(object: *mut u8, name: &[u8]) -> Option<Entry> {
    properties::own(object, Key::String(name).into()).map(|member| Entry::Member(object, member))
}

fn object_member(object: *mut u8, name: &[u8]) -> *mut u8 {
    member_entry(object, name).map_or(core::ptr::null_mut(), Entry::value)
}

/// `std_json_member` for typed decoding: a present `undefined` member stays an `UNDEFINED`
/// node, so the decoder can tell it from an omitted one.
///
/// # Safety
/// `name` must be a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_field(value: *mut u8, name: *mut u8) -> *mut u8 {
    let name = unsafe { crate::runtime::bytes(name) };
    let entry = if tag(value) == OBJECT {
        member_entry(value, name)
    } else {
        properties::lookup(value, Key::String(name).into(), false)
    };
    entry.map_or(core::ptr::null_mut(), |entry| {
        properties::materialized(entry.data())
    })
}

fn member_value(value: *mut u8) -> *mut u8 {
    let value = data(value);
    if matches!(tag(value), ABSENT | UNDEFINED) {
        core::ptr::null_mut()
    } else {
        value
    }
}

/// `value[index]` of an array, or `undefined`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_index(value: *mut u8, index: f64) -> *mut u8 {
    if !checked(value) {
        return core::ptr::null_mut();
    }
    unsafe {
        if word(value, 0) != ARRAY {
            let mut text = [0; 40];
            let len = crate::runtime::number_format(index, &mut text);
            return properties::read(value, Key::String(&text[..len]).into(), false);
        }
        if !(index >= 0.0
            && libm::trunc(index) == index
            && index < f64::from(word(value, MEMBER_COUNT)))
        {
            return core::ptr::null_mut();
        }
    }
    array_element(value, index as u32)
}

fn array_element(value: *mut u8, index: u32) -> *mut u8 {
    member_value(unsafe { object::element(value, index) })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Keys {
    Enumerable,
    EnumerableProperties,
    Names,
    Symbols,
    All,
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_enumerable_keys(value: *mut u8) -> *mut u8 {
    if value.is_null() || std_json_is_null(value) != 0 {
        crate::runtime::ReferenceArray::with_capacity(0).finish()
    } else {
        own_keys(value, Keys::EnumerableProperties).finish()
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_keys(value: *mut u8) -> *mut u8 {
    own_keys(value, Keys::Enumerable).finish()
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_names(value: *mut u8) -> *mut u8 {
    own_keys(value, Keys::Names).finish()
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_symbols(value: *mut u8) -> *mut u8 {
    own_keys(value, Keys::Symbols).finish()
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_own_keys(value: *mut u8) -> *mut u8 {
    own_keys(value, Keys::All).finish()
}

fn own_keys(value: *mut u8, keys: Keys) -> crate::runtime::ReferenceArray {
    let enumerable = matches!(keys, Keys::Enumerable | Keys::EnumerableProperties);
    let property_keys = matches!(keys, Keys::All | Keys::EnumerableProperties);
    if !checked(value) {
        return crate::runtime::ReferenceArray::with_capacity(0);
    }
    unsafe {
        let kind = word(value, 0);
        if keys == Keys::All && !is_object(value) {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Reflect.ownKeys requires an object");
            return crate::runtime::ReferenceArray::with_capacity(0);
        }
        if let Some(len) = view::indexed_length(value) {
            let mut out = crate::runtime::ReferenceArray::with_capacity(len);
            if keys == Keys::Symbols {
                return out;
            }
            let mut push = |name| {
                out.push(if property_keys {
                    std_json_from_string(name)
                } else {
                    name
                })
            };
            let sparse = view::native_schema(value, &[descriptor::ARRAY]).is_some();
            for i in 0..len {
                let present = if kind == ARRAY {
                    tag(object::element(value, i)) != ABSENT
                } else {
                    !sparse || view::array_present(pointer(value, 8), i)
                };
                if present {
                    push(index_text(i));
                }
            }
            if !enumerable && view::bytes_length(value).is_none() {
                push(from_static(static_text!("length")));
            }
            return out;
        }
        let graph = if kind == VIEW {
            view::key_graph(value)
        } else {
            properties::storage(value)
        };
        let count = if graph.is_null() {
            0
        } else {
            word(graph, MEMBER_COUNT)
        };
        let mut out = crate::runtime::ReferenceArray::with_capacity(count);
        for entry in members(graph) {
            let Entry::Member(_, member) = entry else {
                continue;
            };
            let key = object::key(graph, member);
            let flags = entry.attributes();
            let listed = !enumerable || flags & member::ENUMERABLE != 0;
            if flags & member::SYMBOL_KEY != 0 {
                if listed && (keys == Keys::Symbols || property_keys) {
                    out.push(key);
                }
            } else if listed && keys != Keys::Symbols && tag(entry.data()) != ABSENT {
                out.push(if property_keys {
                    key
                } else {
                    std_json_to_string(key)
                });
            }
        }
        out
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_array_constructor_length(value: *mut u8) -> f64 {
    let Some(length) = json_number(value).map(Number::as_f64) else {
        return -1.0;
    };
    if length != f64::from(length as u32) {
        perry_rt_sys::raise_static!(crate::runtime::RANGE_ERROR, "Invalid array length");
    }
    length
}

fn expected(value: *mut u8, kind: u32, what: perry_rt_sys::StaticText) -> bool {
    if tag(value) != kind {
        raise(TYPE_ERROR, what);
        return false;
    }
    true
}

perry_rt_sys::wasm_imports!("__perry_helper";
    fn std_string_to_number(string: *mut u8) -> f64 => {
        perry_rt_sys::number::string_to_number(unsafe { crate::runtime::bytes(string) })
    };
);

/// ECMAScript numeric coercion of JSON primitives.
/// # Safety
/// `value` must be a JSON node or null.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_to_number(value: *mut u8) -> f64 {
    if let Some(number) = json_number(value) {
        return number.as_f64();
    }
    match tag(value) {
        UNDEFINED | ABSENT => f64::NAN,
        STRING => unsafe { std_string_to_number(std_json_to_string(value)) },
        BIGINT => unsafe { crate::integers::std_bigint_to_number(pointer(value, 8).cast()) },
        NULL => 0.0,
        BOOLEAN => f64::from(unsafe { word(value, 8) }),
        _ => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "JSON value is not a number");
            0.0
        }
    }
}

/// A checked JSON number at a typed boundary.
///
/// # Safety
/// `value` is null (undefined) or a live JSON node.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_require_number(value: *mut u8) -> f64 {
    if let Some(number) = json_number(value) {
        return number.as_f64();
    }
    perry_rt_sys::raise_static!(TYPE_ERROR, "JSON value is not a number");
    0.0
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_i64(value: Json) -> i64 {
    json_integer(value)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_u64(value: Json) -> u64 {
    json_integer(value)
}

/// A JSON string used as `string`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_string(value: *mut u8) -> *mut u8 {
    if !expected(value, STRING, static_text!("JSON value is not a string")) {
        return from_static(static_text!(""));
    }
    let bytes = string_bytes(value);
    // SAFETY: the parser validated the UTF-8; the bytes live in the task region.
    unsafe { adopt(bytes.as_ptr() as *mut u8, bytes.len() as u32) }
}

/// A JSON boolean used as `boolean`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_bool(value: *mut u8) -> u32 {
    if !expected(value, BOOLEAN, static_text!("JSON value is not a boolean")) {
        return 0;
    }
    unsafe { word(value, 8) }
}

/// ECMAScript truthiness within the immutable JSON value domain.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_truthy(value: *mut u8) -> u32 {
    unsafe {
        match tag(value) {
            ABSENT | UNDEFINED | NULL => 0,
            BOOLEAN => word(value, 8),
            NUMBER | INT64 | UINT64 => {
                let n = std_json_to_number(value);
                u32::from(n != 0.0 && !n.is_nan())
            }
            STRING => u32::from(word(value, 12) != 0),
            BIGINT => {
                u32::from(!(&*pointer(value, 8).cast::<crate::integers::Integer>()).is_zero())
            }
            ARRAY | OBJECT | EXCEPTION | VIEW | FUNCTION | SYMBOL => 1,
            _ => unreachable!("JSON tag"),
        }
    }
}

/// `typeof value`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_type_of(value: *mut u8) -> *mut u8 {
    from_static(match tag(value) {
        ABSENT | UNDEFINED => static_text!("undefined"),
        FUNCTION => static_text!("function"),
        SYMBOL => static_text!("symbol"),
        BOOLEAN => static_text!("boolean"),
        NUMBER | INT64 | UINT64 => static_text!("number"),
        STRING => static_text!("string"),
        BIGINT => static_text!("bigint"),
        _ => static_text!("object"),
    })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_array(value: *mut u8) -> u32 {
    u32::from(view::array_length(value).is_some())
}

/// Whether a JSON node is the explicit `null` value, distinct from an absent property.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_null(value: *mut u8) -> u32 {
    u32::from(tag(value) == NULL)
}

/// Add a value under `key` to an object, or append it to an array.
fn append(container: *mut u8, value: *mut u8, key: *mut u8) {
    if tag(container) == OBJECT {
        properties::put_member(container, key, value, member::ENUMERABLE);
    } else {
        unsafe { object::push(container, element_value(value)) }
    }
}

/// An array element for `value`: the hole node for an absent value.
fn element_value(value: Json) -> Json {
    if tag(value) == ABSENT {
        object::hole()
    } else {
        data(value)
    }
}

fn set_array_item(array: Json, index: u32, value: Option<Json>) {
    let value = value.map_or_else(object::hole, element_value);
    unsafe { object::set_element(array, index, value) }
}

fn index_digits(index: u32, digits: &mut [u8; 66]) -> &[u8] {
    perry_rt_sys::number::format_integer(u64::from(index), false, 10, digits)
}

fn index_text(index: u32) -> *mut u8 {
    crate::runtime::from_bytes(index_digits(index, &mut [0; 66]))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_object() -> *mut u8 {
    new_node(OBJECT)
}

/// Copy enumerable own properties into an object literal, in ECMAScript key order.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_assign(object: *mut u8, source: *mut u8) {
    if source.is_null() || std_json_is_null(source) != 0 {
        return;
    }
    for key in own_keys(source, Keys::EnumerableProperties).values() {
        let value = properties::std_json_property_read(source, key, false);
        properties::std_json_define(
            object,
            key,
            value,
            core::ptr::null_mut(),
            member::ENUMERABLE,
        );
    }
}

/// `key: value` in an object literal with spreads.
///
/// # Safety
/// `key` must be a `STRING` node.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_set(object: *mut u8, key: *mut u8, value: *mut u8) {
    append(object, value, key);
}

/// A number as a JSON value.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_from_number(value: f64) -> *mut u8 {
    numeric_node(Number::Float(value))
}

/// A string as a JSON value.
///
/// # Safety
/// `value` must be a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_from_string(value: *mut u8) -> *mut u8 {
    // SAFETY: guaranteed by the caller; strings live in the task region.
    let bytes = unsafe { crate::runtime::bytes(value) };
    let scalars = unsafe { (*value.cast::<perry_rt_sys::layout::string::Header>()).scalars };
    string_node_counted(bytes, scalars)
}

/// A scalar or reference node with a single-word payload; booleans are shared.
#[unsafe(export_name = "std_json_from_scalar")]
pub(crate) extern "C" fn scalar_node(kind: u32, payload: u32) -> Json {
    if kind == BOOLEAN {
        return object::boolean(payload != 0);
    }
    let node = new_node(kind);
    unsafe { set_word(node, 8, payload) };
    node
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_check_object(value: *mut u8) {
    if !is_object(value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Expected an object");
    }
}

/// Check the container before a closed schema reads its declared fields.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_require_object(value: *mut u8) {
    expected(value, OBJECT, static_text!("JSON value is not an object"));
}

/// The length of a checked JSON array, for indexed traversal; 0 after a type error.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_length(value: *mut u8) -> u32 {
    if !expected(value, ARRAY, static_text!("JSON value is not an array")) {
        return 0;
    }
    unsafe { object::length(value) }
}

/// Element `index` of an array, null past its end: a hole is the `ABSENT` node and a
/// present `undefined` an `UNDEFINED` node, so decoders can read every element's kind.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_element(value: *mut u8, index: u32) -> *mut u8 {
    unsafe {
        if index >= object::length(value) {
            return core::ptr::null_mut();
        }
        properties::materialized(object::element(value, index))
    }
}
