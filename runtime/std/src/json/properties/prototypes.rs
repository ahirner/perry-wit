//! Built-in prototype registry, prototype chain traversal, and `Object.prototype.toString`.
use super::*;
use core::ptr::{NonNull, null_mut};
use core::sync::atomic::{AtomicPtr, Ordering::Relaxed};

static REGISTRY: AtomicPtr<u8> = AtomicPtr::new(null_mut());
static TO_STRING_TAG: AtomicPtr<u8> = AtomicPtr::new(null_mut());

/// The class name of `value`. Not inlined: each inlined copy of its name table lands in the
/// data section, which every program copies whole.
#[inline(never)]
pub(in crate::json) fn brand(value: Json) -> &'static [u8] {
    unsafe {
        match word(value, 0) {
            VIEW => match word(pointer(value, 12), 0) {
                descriptor::JSON_BYTES => b"Uint8Array",
                descriptor::JSON_BUFFER => b"ArrayBuffer",
                descriptor::JSON_DATA_VIEW => b"DataView",
                descriptor::JSON_DATE => b"Date",
                descriptor::JSON_REGEX => b"RegExp",
                descriptor::JSON_MAP => b"Map",
                descriptor::JSON_SET => b"Set",
                descriptor::ARRAY | descriptor::JSON_TUPLE => b"Array",
                _ => b"Object",
            },
            STRING => b"String",
            SYMBOL => b"Symbol",
            BOOLEAN => b"Boolean",
            BIGINT => b"BigInt",
            NUMBER | INT64 | UINT64 => b"Number",
            FUNCTION => b"Function",
            ARRAY => b"Array",
            EXCEPTION => b"Error",
            _ => b"Object",
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_install_to_string_tag(symbol: Json) {
    TO_STRING_TAG.store(symbol, Relaxed);
}

#[cfg(feature = "own-array-elements")]
#[inline(always)]
fn prototype_tag_intact(_value: Json, _name: &[u8]) -> bool {
    true
}

#[cfg(not(feature = "own-array-elements"))]
fn prototype_tag_intact(value: Json, name: &[u8]) -> bool {
    let storage = property_storage(value, false);
    if storage.is_null() || unsafe { pointer(storage, PROTOTYPE_OFFSET) }.is_null() {
        return true;
    }
    let expected = builtin_prototype(name);
    !expected.is_null() && ancestors(value).skip(1).any(|proto| proto == expected)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_object_to_string(value: Json) -> *mut u8 {
    let (custom, shadowed): (Option<*mut u8>, bool) = if !value.is_null() && is_object(value) {
        #[cfg(not(feature = "own-array-elements"))]
        {
            let sym = TO_STRING_TAG.load(Relaxed);
            if !sym.is_null() {
                let name = Name::from(Key::Symbol(unsafe { word(sym, 8) }));
                let mut found = (None, false);
                for holder in ancestors(value) {
                    let storage = property_storage(holder, false);
                    if let Some(member) = own(storage, name) {
                        let entry = Entry::member(storage, member);
                        let val = if entry.attributes & ACCESSOR == 0 {
                            let tag_val = entry.value();
                            (tag(tag_val) == STRING).then_some(tag_val)
                        } else {
                            None
                        };
                        found = (val, true);
                        break;
                    }
                }
                found
            } else {
                (None, false)
            }
        }
        #[cfg(feature = "own-array-elements")]
        {
            (None, false)
        }
    } else {
        (None, false)
    };
    let tag_bytes = if let Some(tag_val) = custom {
        string_bytes(tag_val)
    } else if value.is_null() || tag(value) == UNDEFINED {
        b"Undefined".as_slice()
    } else if tag(value) == NULL {
        b"Null".as_slice()
    } else {
        let name = brand(value);
        // ES6+ views/collections derive their `Object.prototype.toString` tag from their
        // prototype's `Symbol.toStringTag`, so removing/replacing their prototype or shadowing
        // `Symbol.toStringTag` with a non-string yields "Object".
        let proto_name = unsafe {
            if word(value, 0) == VIEW {
                match word(pointer(value, 12), 0) {
                    descriptor::JSON_BYTES => Some(b"%TypedArray%".as_slice()),
                    descriptor::JSON_BUFFER
                    | descriptor::JSON_DATA_VIEW
                    | descriptor::JSON_MAP
                    | descriptor::JSON_SET => Some(name),
                    _ => None,
                }
            } else {
                None
            }
        };
        if let Some(proto_name) = proto_name
            && (shadowed || !prototype_tag_intact(value, proto_name))
        {
            b"Object".as_slice()
        } else {
            name
        }
    };
    if custom.is_none() && tag_bytes == b"Object" {
        return from_static(static_text!("[object Object]"));
    }
    const OBJECT_TAG: &[u8] = b"[object Object]";
    let mut text = crate::runtime::Buffer::new();
    text.extend_from_slice(&OBJECT_TAG[..8]);
    text.extend_from_slice(tag_bytes);
    text.push(OBJECT_TAG[14]);
    unsafe { text.into_string() }
}

/// Whether `value`'s prototype is `null`, as `Object.create(null)` sets it.
pub(in crate::json) fn has_null_prototype(value: Json) -> bool {
    let storage = property_storage(value, false);
    !storage.is_null() && tag(unsafe { pointer(storage, PROTOTYPE_OFFSET) }) == NULL
}

pub(super) fn builtin_prototype(name: &[u8]) -> Json {
    let registry = REGISTRY.load(Relaxed);
    if registry.is_null() {
        return registry;
    }
    let stored = object_member(registry, name);
    if !stored.is_null() {
        return stored;
    }
    let result = object::new_object(null_mut());
    put_member(registry, string_node(name), result, 0);
    result
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_builtin_prototype(name: *mut u8) -> Json {
    builtin_prototype(unsafe { crate::runtime::bytes(name) })
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_install_prototypes(
    registry: Json,
    child: *mut u8,
    parent: *mut u8,
) -> Json {
    REGISTRY.store(registry, Relaxed);
    let object = builtin_prototype(b"Object");
    unsafe {
        set_word(object, PROTOTYPE_OFFSET, address(new_node(NULL)));
    }
    let global = new_node(OBJECT);
    put_member(global, keys::GLOBAL_THIS.node(), global, 0);
    let proto = |name| builtin_prototype(unsafe { crate::runtime::bytes(name) });
    std_json_set_prototype(proto(child), proto(parent));
    global
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_install_builtin(
    global: Json,
    home: *mut u8,
    name: Json,
    value: Json,
    getter: bool,
) {
    let home = unsafe { crate::runtime::bytes(home) };
    let object = if home.is_empty() {
        // A global function is a class whose prototype exists even where `new` is unsupported.
        let proto = builtin_prototype(string_bytes(name));
        std_json_define(value, keys::PROTOTYPE.node(), proto, null_mut(), PERMANENT);
        put_member(proto, keys::CONSTRUCTOR.node(), value, 0);
        global
    } else if let Some(name) = home.strip_suffix(b".prototype") {
        builtin_prototype(name)
    } else {
        object_member(global, home)
    };
    std_json_define(
        object,
        name,
        value,
        null_mut(),
        if getter { ACCESSOR } else { 0 },
    );
}

pub(super) fn prototype(value: Json) -> Json {
    if matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        return null_mut();
    }
    prototype_from_storage(value, property_storage(value, false))
}

pub(super) fn prototype_from_storage(value: Json, storage: Json) -> Json {
    NonNull::new(storage)
        .and_then(|object| NonNull::new(unsafe { pointer(object.as_ptr(), PROTOTYPE_OFFSET) }))
        .map_or_else(|| builtin_prototype(brand(value)), NonNull::as_ptr)
}

/// What the prototype chain of `array` holds at `index`, which the array itself lacks, as
/// [[Get]] reads it without calling a getter. Keys compare with the index's digits, so the walk
/// parses no key. In the `own-array-elements` build (linked when no prototype can be observed or
/// installed), arrays have no inherited elements so the walk is omitted.
#[cfg(feature = "own-array-elements")]
#[inline(always)]
pub(in crate::json) fn inherited_element(_array: Json, _index: u32) -> Json {
    null_mut()
}

#[cfg(not(feature = "own-array-elements"))]
pub(in crate::json) fn inherited_element(array: Json, index: u32) -> Json {
    if view::bytes_length(array).is_some() {
        return null_mut();
    }
    let mut digits = [0; 66];
    let name = Name::from(Key::String(index_digits(index, &mut digits)));
    for holder in ancestors(prototype(array)) {
        if view::bytes_length(holder).is_some() {
            return view::own_element(holder, index).unwrap_or(null_mut());
        }
        if tag(holder) == ARRAY || view::array_length(holder).is_some() {
            if let Some(value) = view::own_element(holder, index) {
                return value;
            }
            continue;
        }
        let storage = property_storage(holder, false);
        if let Some(member) = own(storage, name) {
            let entry = Entry::member(storage, member);
            return if entry.attributes & ACCESSOR == 0 {
                entry.value()
            } else {
                null_mut()
            };
        }
    }
    null_mut()
}

pub(super) fn ancestors(value: Json) -> impl Iterator<Item = Json> {
    core::iter::successors(NonNull::new(value), |p| NonNull::new(prototype(p.as_ptr())))
        .map(NonNull::as_ptr)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_has_prototype(value: Json, target: Json) -> bool {
    is_object(value) && ancestors(prototype(value)).any(|p| identity(p) == identity(target))
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_instanceof(value: Json, name: *mut u8) -> bool {
    let name = unsafe { crate::runtime::bytes(name) };
    if REGISTRY.load(Relaxed).is_null() {
        return is_object(value) && (name == b"Object" || brand(value) == name);
    }
    std_json_has_prototype(value, builtin_prototype(name))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_get_prototype(value: Json) -> Json {
    if !checked(value) {
        return null_mut();
    }
    NonNull::new(prototype(value)).map_or_else(|| new_node(NULL), NonNull::as_ptr)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_set_prototype(value: Json, parent: Json) -> Json {
    if !checked(value) {
        return value;
    }
    if !is_object(parent) && tag(parent) != NULL {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid prototype");
        return value;
    }
    if prototype(value) == parent {
        return value;
    }
    if crate::weak::is_frozen(value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot change the prototype of a frozen object");
        return value;
    }
    let target = storage(value);
    if target.is_null() {
        return value;
    }
    if ancestors(parent).any(|p| identity(p) == identity(value)) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cyclic prototype");
        return value;
    }
    unsafe {
        set_word(target, PROTOTYPE_OFFSET, address(parent));
    }
    value
}
