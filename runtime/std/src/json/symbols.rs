//! Symbols: `Symbol()`, the `Symbol.for` registry and well-known symbols.
use super::*;
use core::ptr::null_mut;
use perry_rt_sys::json::kind::*;
use reflection::std_json_display;

/// The kind word of a symbol made by `Symbol()`.
const PLAIN: u32 = 0;
/// The kind word of a symbol `Symbol.for` registered.
const REGISTERED: u32 = 1;
/// The kind word of a well-known symbol such as `Symbol.iterator`.
const WELL_KNOWN: u32 = 2;

pub(crate) fn unregistered_symbol(value: Json) -> bool {
    tag(value) == SYMBOL && unsafe { word(value, 12) } != REGISTERED
}

fn symbol(description: *mut u8, kind: u32) -> Json {
    let value = new_node(SYMBOL);
    unsafe {
        set_word(value, 8, address(value));
        set_word(value, 12, kind);
        set_word(value, 16, address(description));
    }
    value
}

/// Whether `key` is the well-known `Symbol.iterator`.
pub(super) fn is_iterator_symbol(key: Json) -> bool {
    // SAFETY: a symbol node has a kind word and a description string.
    tag(key) == SYMBOL
        && unsafe { word(key, 12) } == WELL_KNOWN
        && unsafe { crate::runtime::bytes(pointer(key, 16)) } == b"Symbol.iterator"
}

/// The string conversion of `key`, which raises for a symbol; null after a raise.
pub(super) fn symbol_text(key: Json) -> *mut u8 {
    if tag(key) == SYMBOL {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot convert a Symbol value to a string");
        return null_mut();
    }
    std_json_display(key)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_symbol_new(key: Json) -> Json {
    symbol(if key.is_null() { key } else { symbol_text(key) }, PLAIN)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_symbol_intern(registry: Json, key: Json, registered: bool) -> Json {
    let text = symbol_text(key);
    if text.is_null() {
        return text;
    }
    let entry = object_member(registry, unsafe { crate::runtime::bytes(text) });
    if !entry.is_null() {
        return entry;
    }
    let value = symbol(text, if registered { REGISTERED } else { WELL_KNOWN });
    properties::put_member(registry, text, value, 0);
    value
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_symbol_description(value: Json) -> *mut u8 {
    if tag(value) != SYMBOL {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Expected a symbol");
        return null_mut();
    }
    unsafe { pointer(value, 16) }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_symbol_key_for(value: Json) -> *mut u8 {
    let description = std_symbol_description(value);
    if !description.is_null() && unsafe { word(value, 12) } == REGISTERED {
        description
    } else {
        null_mut()
    }
}
