//! A suspended depth-first writer. Callback calls occur only in generated code.
use super::*;
use crate::runtime::{Buffer, TYPE_ERROR};
use core::ptr::null_mut;
use perry_rt_sys::{json::MAX_DEPTH, layout::array};

#[repr(C)]
struct Frame {
    parent: *mut Frame,
    value: *mut u8,
    keys: *mut u8,
    member: *mut u8,
    index: u32,
    length: u32,
    array: bool,
    written: bool,
}

#[repr(C)]
pub(crate) struct Traversal {
    text: Buffer,
    frame: *mut Frame,
    keys: *mut u8,
    key: *mut u8,
    value: *mut u8,
    depth: u32,
    omitted: bool,
}

fn key_at(keys: *mut u8, index: u32) -> *mut u8 {
    unsafe { pointer(pointer(keys, array::DATA as usize), index as usize * 8) }
}

fn next_member(value: *mut u8, member: &mut *mut u8, key: &[u8]) -> *mut u8 {
    if tag(value) == ARRAY {
        let item = *member;
        if !item.is_null() {
            *member = unsafe { pointer(item, 4) };
        }
        member_value(item)
    } else {
        properties::read(value, Key::String(key), false)
    }
}

fn property_list(value: *mut u8) -> *mut u8 {
    let Some(length) = view::array_length(value) else {
        return null_mut();
    };
    let mut keys = crate::runtime::ReferenceArray::with_capacity(length);
    unsafe {
        let mut member = if word(value, 0) == ARRAY {
            pointer(value, 16)
        } else {
            null_mut()
        };
        for index in 0..length {
            let item = next_member(value, &mut member, index_digits(index, &mut [0; 66]));
            if item.is_null() || !matches!(word(item, 0), STRING | NUMBER | INT64 | UINT64) {
                continue;
            }
            let text = reflection::std_json_display(item);
            let bytes = crate::runtime::bytes(text);
            if keys.values().any(|key| crate::runtime::bytes(key) == bytes) {
                continue;
            }
            keys.push(text);
        }
    }
    keys.finish()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_replacer_begin(value: *mut u8, keys: *mut u8) -> *mut u8 {
    let state = perry_rt_sys::object!(Traversal; text, frame, keys, key, value);
    unsafe {
        state.write(Traversal {
            text: Buffer::new(),
            frame: null_mut(),
            keys: property_list(keys),
            key: from_static(perry_rt_sys::static_text!("")),
            value,
            depth: 0,
            omitted: false,
        })
    };
    state.cast()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_replacer_key(state: &Traversal) -> *mut u8 {
    state.key
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_replacer_value(state: &mut Traversal) -> *mut u8 {
    state.value = view::to_json(state.value);
    state.value
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_replacer_next(state: &mut Traversal, value: *mut u8) -> u32 {
    unsafe {
        let absent = writer::omitted(value);
        let mut emit = !absent;
        if state.frame.is_null() {
            state.omitted = absent;
        } else {
            let frame = &mut *state.frame;
            emit |= frame.array;
            if emit {
                if frame.written {
                    state.text.push(b',');
                }
                frame.written = true;
                if !frame.array {
                    writer::quote(&mut state.text, crate::runtime::bytes(state.key));
                    state.text.push(b':');
                }
            }
        }
        if emit {
            if absent {
                state.text.extend_from_slice(b"null");
            } else if let Some(ok) = writer::write_scalar(&mut state.text, value) {
                if !ok {
                    return 0;
                }
            } else {
                let mut ancestor = state.frame;
                while !ancestor.is_null() {
                    let frame = &*ancestor;
                    if identity(frame.value) == identity(value) {
                        perry_rt_sys::raise_static!(
                            TYPE_ERROR,
                            "Converting circular structure to JSON"
                        );
                        return 0;
                    }
                    ancestor = frame.parent;
                }
                if state.depth >= MAX_DEPTH {
                    perry_rt_sys::raise_static!(
                        TYPE_ERROR,
                        "JSON nesting exceeds the supported depth"
                    );
                    return 0;
                }
                let length = view::array_length(value);
                let keys = if length.is_some() {
                    null_mut()
                } else if !state.keys.is_null() {
                    state.keys
                } else {
                    std_json_keys(value)
                };
                let frame = perry_rt_sys::object!(Frame; parent, value, keys, member);
                frame.write(Frame {
                    parent: state.frame,
                    value,
                    keys,
                    index: 0,
                    member: if word(value, 0) == ARRAY {
                        pointer(value, 16)
                    } else {
                        null_mut()
                    },
                    length: length.unwrap_or_else(|| word(keys, array::LEN as usize)),
                    array: length.is_some(),
                    written: false,
                });
                state.text.push(if length.is_some() { b'[' } else { b'{' });
                state.frame = frame;
                state.depth += 1;
            }
        }
        while !state.frame.is_null() {
            let frame = &mut *state.frame;
            if frame.index < frame.length {
                state.key = if frame.array {
                    index_text(frame.index)
                } else {
                    key_at(frame.keys, frame.index)
                };
                frame.index += 1;
                state.value = next_member(
                    frame.value,
                    &mut frame.member,
                    crate::runtime::bytes(state.key),
                );
                return 1;
            }
            state.text.push(if frame.array { b']' } else { b'}' });
            state.frame = frame.parent;
            state.depth -= 1;
        }
        0
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_replacer_finish(state: &mut Traversal) -> *mut u8 {
    if state.omitted {
        return null_mut();
    }
    unsafe { core::mem::take(&mut state.text).into_string() }
}
