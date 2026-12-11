//! ECMAScript serialization of graph nodes and native storage views.
use super::*;
use crate::runtime::Buffer;
use perry_rt_sys::{json::MAX_DEPTH, number::format_integer};

pub(super) fn append_number(text: &mut Buffer, number: Number) {
    let (magnitude, negative) = match number {
        Number::Float(number) => {
            if number.is_finite() {
                let mut digits = [0; 40];
                text.extend_from_slice(crate::runtime::number_format(number, &mut digits));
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
fn quote(text: &mut Buffer, string: *mut u8) {
    let header = unsafe { &*string.cast::<perry_rt_sys::layout::string::Header>() };
    let bytes = string_bytes(string);
    if header.flags & perry_rt_sys::layout::string::UNPAIRED != 0 {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        text.push(b'"');
        let mut from = 0;
        for entry in unsafe { header.unpaired() } {
            let to = (entry.offset - header.offset) as usize;
            perry_rt_sys::json::quote_contents(&bytes[from..to], |part| {
                text.extend_from_slice(part)
            });
            let unit = usize::from(entry.unit);
            text.extend_from_slice(&[
                b'\\',
                b'u',
                b'd',
                HEX[(unit >> 8) & 15],
                HEX[(unit >> 4) & 15],
                HEX[unit & 15],
            ]);
            from = to + 3;
        }
        perry_rt_sys::json::quote_contents(&bytes[from..], |part| text.extend_from_slice(part));
        text.push(b'"');
        return;
    }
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
        STRING => quote(text, value),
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

/// Traverse containers on a bounded stack shared by native and graph values. False for a
/// container inside itself, a cycle; true once written or after a raise, such as for a
/// structure deeper than the stack.
fn value_text(text: &mut Buffer, value: Json) -> bool {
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
                    VIEW if !stack.is_full() && view::write_numeric_array(text, current) => {}
                    VIEW => {
                        current = view::std_json_snapshot(view::to_json(current));
                        continue;
                    }
                    EXCEPTION | ITERATOR => {
                        current = properties::storage(current);
                        continue;
                    }
                    ARRAY | OBJECT if stack.iter().any(|open| open.node == current) => {
                        return false;
                    }
                    ARRAY | OBJECT if stack.is_full() => {
                        view::stack_exceeded();
                        return true;
                    }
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
                    quote(text, key);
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
    serialize(reflection::box_slot(bits, tag, schema))
}

fn serialize(value: Json) -> *mut u8 {
    if omitted(value) {
        return core::ptr::null_mut();
    }
    let mut text = Buffer::new();
    if !value_text(&mut text, value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Converting circular structure to JSON");
        return core::ptr::null_mut();
    }
    unsafe { text.into_string() }
}
