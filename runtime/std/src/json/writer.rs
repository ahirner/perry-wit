//! ECMAScript serialization of graph nodes and native storage views.
use super::*;
use crate::runtime::Buffer;
use perry_rt_sys::{json::MAX_DEPTH, number::format_integer};

pub(super) fn append_number(text: &mut Buffer, number: Number) {
    let (magnitude, negative) = match number {
        Number::Float(number) => {
            if number.is_finite() {
                let mut digits = [0; 40];
                let len = crate::runtime::number_format(number, &mut digits);
                text.extend_from_slice(&digits[..len]);
            } else {
                text.extend_from_slice(b"null");
            }
            return;
        }
        Number::Signed(value) => (value.unsigned_abs(), value < 0),
        Number::Unsigned(value) => (value, false),
    };
    let mut digits = [0; 66];
    text.extend_from_slice(format_integer(magnitude, negative, 10, &mut digits));
}

/// Append a JSON string literal, quotes included.
pub(super) fn quote(text: &mut Buffer, bytes: &[u8]) {
    let prefix = perry_rt_sys::json::unescaped_prefix(bytes);
    // The prefix lies within a slice, so adding the quotes cannot overflow.
    text.reserve(prefix + 2);
    let (out, _) = text.spare();
    // The reservation covers both quotes and the prefix. Input strings never alias the output.
    unsafe {
        out.write(b'"');
        core::ptr::copy_nonoverlapping(bytes.as_ptr(), out.add(1), prefix);
        out.add(prefix + 1).write(b'"');
    }
    if prefix == bytes.len() {
        text.advance(prefix + 2);
    } else {
        text.advance(prefix + 1);
        perry_rt_sys::json::quote_contents(&bytes[prefix..], |part| text.extend_from_slice(part));
        text.push(b'"');
    }
}

/// Write a scalar JSON node (`Number`, `null`, `boolean`, `string`, or `BigInt` error).
/// Returns `Some(ok)` if `value` was a scalar (`ok = false` on `BigInt`), or `None` for containers.
pub(super) unsafe fn write_scalar(text: &mut Buffer, value: *mut u8) -> Option<bool> {
    if let Some(number) = json_number(value) {
        append_number(text, number);
        return Some(true);
    }
    match tag(value) {
        NULL | ABSENT | UNDEFINED | FUNCTION | SYMBOL => text.extend_from_slice(b"null"),
        BOOLEAN => text.extend_from_slice(if unsafe { word(value, 8) } != 0 {
            b"true"
        } else {
            b"false"
        }),
        STRING => quote(text, string_bytes(value)),
        BIGINT => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Do not know how to serialize a BigInt");
            return Some(false);
        }
        _ => return None,
    }
    Some(true)
}

pub(super) fn omitted(entry: Json) -> bool {
    matches!(tag(data(entry)), ABSENT | UNDEFINED | FUNCTION | SYMBOL)
}

/// Traverse containers on a bounded stack shared by native and graph values. `METHODS` is
/// whether the module creates callable nodes, so that a value may have a `toJSON` method.
fn value_text<const METHODS: bool>(text: &mut Buffer, value: Json) -> bool {
    #[derive(Clone, Copy)]
    struct Open {
        node: *mut u8,
        next: u32,
        written: bool,
    }
    let mut stack = arrayvec::ArrayVec::<Open, { MAX_DEPTH as usize }>::new();
    let mut current = data(value);
    unsafe {
        loop {
            if let Some(ok) = write_scalar(text, current) {
                if !ok {
                    return true;
                }
            } else {
                match tag(current) {
                    OBJECT | VIEW if METHODS && properties::has_to_json_method(current) => {
                        // Calling the method needs guest dispatch from the serializer.
                        perry_rt_sys::raise_static!(
                            TYPE_ERROR,
                            "JSON.stringify of a value with a toJSON method is not supported"
                        );
                        return true;
                    }
                    VIEW if !stack.is_full() && view::write_numeric_array(text, current) => {}
                    VIEW => {
                        current = view::std_json_snapshot(view::to_json(current));
                        continue;
                    }
                    EXCEPTION => {
                        current = properties::storage(current);
                        continue;
                    }
                    ARRAY | OBJECT if stack.is_full() => return false,
                    kind @ (ARRAY | OBJECT) => {
                        text.push(if kind == ARRAY { b'[' } else { b'{' });
                        stack.push(Open {
                            node: current,
                            next: 0,
                            written: false,
                        });
                    }
                    _ => return false,
                }
            }
            // The next member to write, closing the containers that are done.
            loop {
                let Some(container) = stack.last_mut() else {
                    return true;
                };
                let node = container.node;
                let object = word(node, 0) == OBJECT;
                let count = word(node, MEMBER_COUNT);
                // Only enumerable string-keyed members with a serializable value are written.
                let next = if object {
                    (container.next..count).find_map(|index| {
                        let member = perry_rt_sys::json::object::member(node, index)?;
                        let entry = Entry::member(node, member);
                        (entry.attributes & (member::ENUMERABLE | member::SYMBOL_KEY)
                            == member::ENUMERABLE
                            && !omitted(entry.data()))
                        .then_some((index, Some((member, entry))))
                    })
                } else {
                    (container.next < count).then_some((container.next, None))
                };
                let Some((next, member)) = next else {
                    text.push(if object { b'}' } else { b']' });
                    stack.pop();
                    continue;
                };
                if container.written {
                    text.push(b',');
                }
                current = if let Some((member, entry)) = member {
                    let key = perry_rt_sys::json::object::key(node, member);
                    quote(text, string_bytes(key));
                    text.push(b':');
                    entry.data()
                } else {
                    data(perry_rt_sys::json::object::element(node, next))
                };
                container.next = next + 1;
                container.written = true;
                break;
            }
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_stringify(bits: u64, tag: i32, schema: *mut u8) -> *mut u8 {
    serialize::<false>(reflection::box_slot(bits, tag, schema))
}

/// [std_json_stringify] for a module that creates callable nodes.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_stringify_methods(
    bits: u64,
    tag: i32,
    schema: *mut u8,
) -> *mut u8 {
    serialize::<true>(reflection::box_slot(bits, tag, schema))
}

fn serialize<const METHODS: bool>(value: Json) -> *mut u8 {
    if omitted(value) {
        return core::ptr::null_mut();
    }
    let mut text = Buffer::new();
    if !value_text::<METHODS>(&mut text, value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Converting circular structure to JSON");
        return core::ptr::null_mut();
    }
    unsafe { text.into_string() }
}
