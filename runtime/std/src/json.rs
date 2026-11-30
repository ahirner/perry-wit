//! JSON values (`JSON.parse`) and the writer behind typed `JSON.stringify`.
//!
//! Object members retain their insertion positions. Mutable properties refer to the original
//! value. Parsed members carry their value inline. Both use the same lookup and key order.
mod properties;
use perry_rt_sys::json::member;
use properties::{Key, data};
mod order;
pub(crate) mod reflection;
mod replacer;
mod view;
mod writer;

use perry_rt_sys::{number::Number, static_text};
pub(crate) use reflection::std_json_display;

use crate::runtime::{TYPE_ERROR, adopt, from_static, raise, scalars_length};

use perry_rt_sys::json::{
    MEMBER_COUNT, METADATA as CANONICAL, address, array_index, function, kind::*, link_child,
    new_node, node, pointer, set_word, word,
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

/// `value[name]`: the member, or `undefined`. Duplicate keys resolve to the last one.
///
/// # Safety
/// `name` must be a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_member(value: *mut u8, name: *mut u8) -> *mut u8 {
    properties::read(
        value,
        Key::String(unsafe { crate::runtime::bytes(name) }),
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
                let child = children(value).nth(array_index(name)? as usize)?;
                if word(child, 0) == ABSENT {
                    return None;
                }
                child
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

fn children(container: Json) -> impl Iterator<Item = Json> {
    let link = |value: Json, offset| {
        (!value.is_null())
            .then(|| unsafe { pointer(value, offset) })
            .filter(|p| !p.is_null())
    };
    core::iter::successors(link(container, perry_rt_sys::json::FIRST), move |&child| {
        link(child, perry_rt_sys::json::NEXT)
    })
}

/// The last member node named `name`, including absent and `undefined` placeholders.
fn member_node(value: *mut u8, name: &[u8]) -> *mut u8 {
    properties::own(value, Key::String(name))
}

fn object_member(value: *mut u8, name: &[u8]) -> *mut u8 {
    member_value(member_node(value, name))
}

/// `std_json_member` for typed decoding: a present `undefined` member stays an `UNDEFINED`
/// node, so the decoder can tell it from an omitted one.
///
/// # Safety
/// `name` must be a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_field(value: *mut u8, name: *mut u8) -> *mut u8 {
    let key = Key::String(unsafe { crate::runtime::bytes(name) });
    if tag(value) == OBJECT {
        return data(properties::own(value, key));
    }
    properties::lookup(value, key, false)
        .map(|entry| properties::materialized(data(entry)))
        .unwrap_or_default()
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
            return properties::read(value, Key::String(&text[..len]), false);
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
    children(value)
        .nth(index as usize)
        .map(member_value)
        .unwrap_or_default()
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
            let mut graph = children(if kind == ARRAY {
                value
            } else {
                core::ptr::null_mut()
            });
            let sparse = view::native_schema(value, &[descriptor::ARRAY]).is_some();
            for i in 0..len {
                let present = if kind == ARRAY {
                    graph.next().is_some_and(|entry| tag(data(entry)) != ABSENT)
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
        if keys != Keys::Symbols {
            for entry in children(ordered_strings(graph, !enumerable)) {
                if tag(data(entry)) != ABSENT {
                    let key = pointer(entry, perry_rt_sys::json::KEY);
                    out.push(if property_keys {
                        key
                    } else {
                        std_json_to_string(key)
                    });
                }
            }
        }
        if keys == Keys::Symbols || property_keys {
            for entry in children(graph) {
                let flags = properties::flags(entry);
                if flags & member::SYMBOL_KEY != 0
                    && (!enumerable || flags & member::ENUMERABLE != 0)
                {
                    out.push(pointer(entry, perry_rt_sys::json::KEY));
                }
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

fn key_bytes(member: Json) -> &'static [u8] {
    string_bytes(unsafe { pointer(member, perry_rt_sys::json::KEY) })
}

/// Return an object view with its members in ECMAScript property order: ascending array-index
/// keys followed by remaining keys in creation order, where a repeated key keeps its first
/// position and takes its last value. Reordered members are allocated in a fresh traced object.
fn canonical(object: *mut u8) -> *mut u8 {
    ordered_strings(object, false)
}

fn ordered_strings(object: *mut u8, hidden: bool) -> *mut u8 {
    unsafe {
        if object.is_null() || word(object, CANONICAL) != 0 {
            return object;
        }
        let count = word(object, MEMBER_COUNT) as usize;
        let size = (count * 2).next_power_of_two();
        let words = count * 2 + size;
        let mut local = [0u32; 128];
        let scratch = if words <= local.len() {
            &mut local[..words]
        } else {
            let data = crate::runtime::alloc((words * 4) as u32) as *mut u32;
            // SAFETY: a fresh block of `words` words, with no collection during canonicalization.
            core::ptr::write_bytes(data, 0, words);
            core::slice::from_raw_parts_mut(data, words)
        };
        // Each entry keeps its first insertion position and its final member node.
        let (entries, table) = scratch.split_at_mut(count * 2);
        let entries = entries.as_chunks_mut::<2>().0;
        let mut unique = 0;
        let mut changed = false;
        for child in children(object) {
            let flags = properties::flags(child);
            if flags & member::SYMBOL_KEY != 0 || !hidden && flags & member::ENUMERABLE == 0 {
                changed = true;
                continue;
            }
            let key = key_bytes(child);
            let hash = key.iter().fold(0x811c_9dc5u32, |h, &b| {
                (h ^ u32::from(b)).wrapping_mul(0x0100_0193)
            });
            let mut at = hash as usize & (size - 1);
            loop {
                match table[at] {
                    0 => {
                        table[at] = unique as u32 + 1;
                        entries[unique] = [unique as u32, address(child)];
                        unique += 1;
                        break;
                    }
                    slot if key_bytes(node(entries[slot as usize - 1][1])) == key => {
                        entries[slot as usize - 1][1] = address(child);
                        changed = true;
                        break;
                    }
                    _ => at = (at + 1) & (size - 1),
                }
            }
        }
        let entries = &mut entries[..unique];
        let order = |entry: [u32; 2]| match array_index(key_bytes(node(entry[1]))) {
            Some(index) => (0, index),
            None => (1, entry[0]),
        };
        if !entries
            .windows(2)
            .all(|pair| order(pair[0]) <= order(pair[1]))
        {
            heap_sort(entries, |a, b| order(*a).cmp(&order(*b)));
            changed = true;
        }
        if !changed {
            set_word(object, CANONICAL, u32::from(!hidden));
            return object;
        }
        let ordered = new_node(OBJECT);
        for &[_, member] in entries.iter() {
            append(ordered, node(member), pointer(node(member), 24));
        }
        set_word(ordered, CANONICAL, u32::from(!hidden));
        ordered
    }
}

fn heap_sort<T>(items: &mut [T], compare: impl Fn(&T, &T) -> core::cmp::Ordering) {
    let sift = |items: &mut [T], mut root: usize| {
        while root < items.len() / 2 {
            let mut child = root * 2 + 1;
            if child + 1 < items.len() && compare(&items[child], &items[child + 1]).is_lt() {
                child += 1;
            }
            if !compare(&items[root], &items[child]).is_lt() {
                break;
            }
            items.swap(root, child);
            root = child;
        }
    };
    for root in (0..items.len() / 2).rev() {
        sift(items, root);
    }
    for end in (1..items.len()).rev() {
        items.swap(0, end);
        sift(&mut items[..end], 0);
    }
}

/// Link a value without changing its identity or its siblings in another container.
fn append(object: *mut u8, value: *mut u8, key: *mut u8) {
    if tag(object) == OBJECT {
        properties::copy_member(object, value, key);
    } else {
        unsafe { link_child(object, array_item(data(value))) }
    }
}

fn array_item(value: Json) -> Json {
    if tag(value) == ABSENT {
        return new_node(ABSENT);
    }
    scalar_node(MEMBER, address(properties::materialized(value)))
}

fn set_array_item(array: Json, index: u32, value: Option<Json>) {
    use perry_rt_sys::json::{FIRST, NEXT};
    unsafe {
        let item = value.map_or_else(|| new_node(ABSENT), array_item);
        let count = word(array, MEMBER_COUNT);
        if index >= count {
            for _ in count..index {
                link_child(array, new_node(ABSENT));
            }
            link_child(array, item);
        } else {
            let mut link = array.add(FIRST).cast::<u32>();
            for _ in 0..index {
                link = node(*link).add(NEXT).cast();
            }
            let previous = node(*link);
            set_word(item, NEXT, word(previous, NEXT));
            set_word(previous, NEXT, 0);
            *link = address(item);
            if index + 1 == count {
                set_word(array, 8, address(item));
            }
        }
    }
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
/// `key` must be a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_set(object: *mut u8, key: *mut u8, value: *mut u8) {
    // SAFETY: guaranteed by the caller; strings live in the task region.
    let key = string_node(unsafe { crate::runtime::bytes(key) });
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

/// A scalar or reference node with a single-word payload.
#[unsafe(export_name = "std_json_from_scalar")]
pub(crate) extern "C" fn scalar_node(kind: u32, payload: u32) -> Json {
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

/// Start linear traversal of a checked JSON array.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_first(value: *mut u8) -> *mut u8 {
    if !expected(value, ARRAY, static_text!("JSON value is not an array")) {
        return core::ptr::null_mut();
    }
    node(unsafe { word(value, 16) })
}

/// Advance a checked array traversal along node links, returning null at the end.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_next(value: *mut u8) -> *mut u8 {
    if value.is_null() {
        core::ptr::null_mut()
    } else {
        node(unsafe { word(value, 4) })
    }
}
