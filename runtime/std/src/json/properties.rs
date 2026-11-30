use super::*;
use core::ptr::{NonNull, null_mut};
use core::sync::atomic::{AtomicPtr, Ordering::Relaxed};
use perry_rt_sys::json::{
    KEY, PROTOTYPE_OFFSET,
    member::{self, ACCESSOR, ENUMERABLE, NATIVE_FIELD, PERMANENT, READ_ONLY, SYMBOL_KEY},
};

#[derive(Clone, Copy)]
pub(super) enum Key<'a> {
    String(&'a [u8]),
    Symbol(u32),
}

impl Key<'_> {
    unsafe fn matches(self, member: Json) -> bool {
        unsafe {
            let key = pointer(member, KEY);
            match self {
                Self::String(name) => word(key, 0) == STRING && string_bytes(key) == name,
                Self::Symbol(id) => word(key, 0) == SYMBOL && word(key, 8) == id,
            }
        }
    }
}

pub(super) fn own(object: Json, key: Key) -> Json {
    if let Some(object) = NonNull::new(object) {
        let tail = unsafe { pointer(object.as_ptr(), 8) };
        if !tail.is_null() && unsafe { key.matches(tail) } {
            return tail;
        }
    }
    children(object)
        .filter(|&child| unsafe { key.matches(child) })
        .last()
        .unwrap_or_default()
}

pub(super) fn storage(value: Json) -> Json {
    property_storage(value, true)
}

fn property_storage(value: Json, create: bool) -> Json {
    unsafe {
        match tag(value) {
            OBJECT => value,
            EXCEPTION => pointer(value, 16),
            FUNCTION if create => reflection::function_properties(value, null_mut()),
            FUNCTION => pointer(value, function::PROPERTIES),
            VIEW => view::record_storage(value, create),
            _ => null_mut(),
        }
    }
}

static REGISTRY: AtomicPtr<u8> = AtomicPtr::new(null_mut());

fn brand(value: Json) -> &'static [u8] {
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

fn builtin_prototype(name: &[u8]) -> Json {
    let registry = REGISTRY.load(Relaxed);
    if registry.is_null() {
        return registry;
    }
    let stored = object_member(registry, name);
    if !stored.is_null() {
        return stored;
    }
    let result = new_node(OBJECT);
    append_member(registry, string_node(name), result, 0);
    result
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
    append_member(global, string_node(b"globalThis"), global, 0);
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
        if unsafe { word(value, function::CONSTRUCTIBLE) } != 0 {
            let proto = builtin_prototype(string_bytes(name));
            std_json_define(
                value,
                string_node(b"prototype"),
                proto,
                null_mut(),
                PERMANENT,
            );
            append_member(proto, string_node(b"constructor"), value, 0);
        }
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

fn prototype(value: Json) -> Json {
    if matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        return null_mut();
    }
    NonNull::new(property_storage(value, false))
        .and_then(|object| NonNull::new(unsafe { pointer(object.as_ptr(), PROTOTYPE_OFFSET) }))
        .map_or_else(|| builtin_prototype(brand(value)), NonNull::as_ptr)
}

fn ancestors(value: Json) -> impl Iterator<Item = Json> {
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

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_generator(
    table: &mut crate::weak::Collection,
    resume: Json,
) -> Json {
    let object = new_object(builtin_prototype(b"Generator"));
    crate::weak::std_weak_set(table, object, resume);
    object
}

pub(super) fn new_object(parent: Json) -> Json {
    let object = new_node(OBJECT);
    unsafe {
        set_word(object, PROTOTYPE_OFFSET, address(parent));
    }
    object
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_create(parent: Json, descriptors: Json) -> Json {
    if !is_object(parent) && tag(parent) != NULL {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid prototype");
        return null_mut();
    }
    let object = new_object(parent);
    if !descriptors.is_null() {
        std_json_define_properties(object, descriptors);
    }
    object
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_define_properties(object: Json, descriptors: Json) -> Json {
    for key in own_keys(descriptors, Keys::EnumerableProperties).values() {
        std_json_define_property(object, key, std_json_property_read(descriptors, key, false));
    }
    object
}

#[unsafe(export_name = "std_json_data")]
pub(super) extern "C" fn data(member: Json) -> Json {
    if tag(member) == MEMBER {
        unsafe { pointer(member, member::VALUE) }
    } else {
        member
    }
}

pub(super) fn flags(entry: Json) -> u32 {
    match tag(entry) {
        MEMBER => unsafe { word(entry, member::FLAGS) },
        _ => ENUMERABLE,
    }
}

pub(super) fn materialized(data: Json) -> Json {
    NonNull::new(data).map_or_else(|| new_node(UNDEFINED), NonNull::as_ptr)
}

pub(super) fn append_member(object: Json, key: Json, value: Json, flags: u32) -> Json {
    store_member(object, null_mut(), key, value, null_mut(), flags)
}

pub(super) unsafe fn copy_storage(object: Json) -> Json {
    let out = new_node(OBJECT);
    unsafe {
        set_word(out, PROTOTYPE_OFFSET, word(object, PROTOTYPE_OFFSET));
        for entry in children(object) {
            copy_member(out, entry, pointer(entry, KEY));
        }
    }
    out
}

pub(super) fn copy_member(object: Json, entry: Json, key: Json) {
    let flags = flags(entry);
    let setter = accessor(entry, true);
    store_member(object, null_mut(), key, data(entry), setter, flags);
}

fn store_member(
    object: Json,
    prior: Json,
    key: Json,
    value: Json,
    setter: Json,
    flags: u32,
) -> Json {
    unsafe {
        let entry = if tag(prior) == MEMBER {
            prior
        } else {
            let entry = new_node(MEMBER);
            set_word(entry, KEY, address(key));
            link_child(object, entry);
            entry
        };
        let symbol = u32::from(tag(key) == SYMBOL) * SYMBOL_KEY;
        set_word(entry, member::FLAGS, flags | symbol);
        set_word(entry, member::VALUE, address(materialized(value)));
        set_word(entry, member::SETTER, address(setter));
        set_word(object, CANONICAL, 0);
        entry
    }
}

fn destination(value: Json, key: Json) -> Option<(Json, Json, Json)> {
    if !checked(value) {
        return None;
    }
    if crate::weak::is_frozen(value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot write a frozen property");
        return None;
    }
    let object = storage(value);
    if object.is_null() {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot define property");
        return None;
    }
    let key = unsafe { std_json_property_key(key) };
    Some((object, key, own(object, key_from(key))))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_define(
    value: Json,
    key: Json,
    data: Json,
    setter: Json,
    flags: u32,
) {
    let Some((object, key, prior)) = destination(value, key) else {
        return;
    };
    let merge = flags & self::flags(prior) & ACCESSOR != 0;
    let preserve = |value: Json, offset| {
        if merge && value.is_null() {
            unsafe { pointer(prior, offset) }
        } else {
            value
        }
    };
    let getter = preserve(data, member::VALUE);
    let setter = preserve(setter, member::SETTER);
    store_member(object, prior, key, getter, setter, flags);
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_define_property(object: Json, key: Json, desc: Json) -> Json {
    let Some((target, key, prior)) = destination(object, key) else {
        return object;
    };
    if !checked(desc) {
        return object;
    }
    let field = |name| lookup(desc, Key::String(name), true).map(member_value);
    let get = field(b"get");
    let set = field(b"set");
    let value = field(b"value");
    let writable = field(b"writable");
    let defines_accessor = get.is_some() || set.is_some();
    if defines_accessor && (value.is_some() || writable.is_some())
        || [get, set]
            .into_iter()
            .flatten()
            .any(|f| !f.is_null() && unsafe { word(f, 0) } != FUNCTION)
    {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid property descriptor");
        return object;
    }
    let mut attributes = if prior.is_null() {
        READ_ONLY | PERMANENT
    } else {
        flags(prior)
    };
    for (field, flag, invert) in [
        (field(b"enumerable"), ENUMERABLE, false),
        (field(b"configurable"), PERMANENT, true),
        (writable, READ_ONLY, true),
    ] {
        if let Some(field) = field {
            if (std_json_truthy(field) != 0) != invert {
                attributes |= flag;
            } else {
                attributes &= !flag;
            }
        }
    }
    let was_accessor = flags(prior) & ACCESSOR != 0;
    let is_accessor = defines_accessor || was_accessor && value.is_none() && writable.is_none();
    let prior_value = if was_accessor == is_accessor {
        member_value(prior)
    } else {
        null_mut()
    };
    let (data, setter) = if is_accessor {
        attributes |= ACCESSOR;
        (
            get.unwrap_or(prior_value),
            set.unwrap_or_else(|| accessor(prior, true)),
        )
    } else {
        attributes &= !ACCESSOR;
        (value.unwrap_or(prior_value), null_mut())
    };
    store_member(target, prior, key, data, setter, attributes);
    object
}

/// A present property can hold the null pointer used to represent undefined.
pub(super) fn lookup(mut value: Json, key: Key, inherited: bool) -> Option<Json> {
    if !checked(value) {
        return None;
    }
    while !matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        let native = tag(value) == VIEW;
        let function_field =
            tag(value) == FUNCTION && matches!(key, Key::String(b"length" | b"prototype"));
        let member = own(property_storage(value, function_field), key);
        if !member.is_null()
            && tag(data(member)) != ABSENT
            && (!native || tag(member) == MEMBER && flags(member) & NATIVE_FIELD == 0)
        {
            return Some(member);
        }
        if let Key::String(name) = key
            && let Some(value) = builtin_property(value, name)
        {
            return Some(value);
        }
        if !inherited {
            break;
        }
        value = prototype(value);
    }
    None
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_property_key(key: Json) -> Json {
    if matches!(tag(key), STRING | SYMBOL) {
        key
    } else {
        unsafe { std_json_from_string(reflection::std_json_display(key)) }
    }
}

fn key_from(value: Json) -> Key<'static> {
    unsafe {
        let key = std_json_property_key(value);
        if tag(key) == SYMBOL {
            Key::Symbol(word(key, 8))
        } else {
            Key::String(string_bytes(key))
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_property_write(
    object: Json,
    key: Json,
    value: Json,
    resolve: bool,
) -> Json {
    let key = unsafe { std_json_property_key(key) };
    let name = key_from(key);
    if let Some(entry) = lookup(object, name, true)
        && flags(entry) & (READ_ONLY | ACCESSOR) != 0
    {
        if resolve && !accessor(entry, true).is_null() {
            return entry;
        }
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot write property");
        return value;
    }
    if tag(object) == ARRAY
        && let Key::String(name) = name
        && let Some(index) = array_index(name)
    {
        if crate::weak::is_frozen(object) {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot write a frozen property");
        } else {
            set_array_item(object, index, Some(value));
        }
    } else if let Some((target, key, prior)) = destination(object, key) {
        let attributes = flags(prior) & !NATIVE_FIELD;
        store_member(target, prior, key, value, null_mut(), attributes);
    }
    value
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_property_read(value: Json, key: Json, resolve: bool) -> Json {
    read(value, key_from(key), resolve)
}

pub(super) fn read(value: Json, key: Key, resolve: bool) -> Json {
    if matches!(key, Key::String(b"description")) && tag(value) == SYMBOL {
        let text = reflection::std_symbol_description(value);
        return NonNull::new(text)
            .map_or(null_mut(), |s| unsafe { std_json_from_string(s.as_ptr()) });
    }
    match lookup(value, key, true) {
        Some(entry) if flags(entry) & ACCESSOR == 0 => member_value(entry),
        Some(entry) if resolve && !accessor(entry, false).is_null() => entry,
        _ => null_mut(),
    }
}

#[unsafe(export_name = "std_json_accessor")]
pub(crate) extern "C" fn accessor(entry: Json, write: bool) -> Json {
    if flags(entry) & ACCESSOR == 0 {
        return null_mut();
    }
    let slot = if write { member::SETTER } else { member::VALUE };
    member_value(unsafe { pointer(entry, slot) })
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_has_property(
    value: Json,
    key: Json,
    inherited: bool,
) -> bool {
    if !checked(value) {
        return false;
    }
    if inherited && !is_object(value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "right operand of 'in' must be an object");
        return false;
    }
    lookup(value, key_from(key), inherited).is_some()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_extensible(value: Json) -> bool {
    is_object(value) && !crate::weak::is_frozen(value)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_descriptors(value: Json) -> Json {
    let result = new_node(OBJECT);
    for key in own_keys(value, Keys::All).values() {
        append_member(result, key, std_json_descriptor(value, key), ENUMERABLE);
    }
    result
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_descriptor(value: Json, key: Json) -> Json {
    let name = key_from(key);
    let Some(entry) = lookup(value, name, false) else {
        return null_mut();
    };
    let mut attrs = flags(entry);
    if crate::weak::is_frozen(value) || unsafe { word(value, 0) } == STRING {
        attrs |= READ_ONLY | PERMANENT;
    }
    if matches!(name, Key::String(b"length"))
        && (view::array_length(value).is_some() || unsafe { word(value, 0) } == STRING)
    {
        attrs = (attrs & !ENUMERABLE) | PERMANENT;
    }
    let result = new_node(OBJECT);
    let write = |key: &[u8], v| append_member(result, string_node(key), v, ENUMERABLE);
    let boolean = |test| scalar_node(BOOLEAN, u32::from(test));
    write(b"enumerable", boolean(attrs & ENUMERABLE != 0));
    write(b"configurable", boolean(attrs & PERMANENT == 0));
    if attrs & ACCESSOR != 0 {
        write(b"get", member_value(entry));
        write(b"set", accessor(entry, true));
    } else {
        write(b"value", member_value(entry));
        write(b"writable", boolean(attrs & READ_ONLY == 0));
    }
    result
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_enumerable_property(object: Json, key: Json) -> bool {
    lookup(object, key_from(key), false).is_some_and(|entry| flags(entry) & ENUMERABLE != 0)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_delete(value: Json, key: Json) -> bool {
    if !checked(value) {
        return false;
    }
    let key = key_from(key);
    if crate::weak::is_frozen(value) {
        return lookup(value, key, false).is_none();
    }
    if let Some(len) = view::array_length(value)
        && let Key::String(name) = key
    {
        if name == b"length" {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot delete property 'length' of an array");
            return false;
        }
        if let Some(index) = array_index(name).filter(|i| *i < len) {
            unsafe {
                if word(value, 0) == ARRAY {
                    set_array_item(value, index, None);
                } else {
                    let schema = pointer(value, 12);
                    if word(schema, 0) == descriptor::ARRAY {
                        perry_rt_sys::array_hole(pointer(value, 8), index, word(schema, 8));
                    }
                }
            }
        }
        return true;
    }
    let object = storage(value);
    let mut previous: Json = null_mut();
    for child in children(object) {
        unsafe {
            if key.matches(child) {
                if flags(child) & PERMANENT != 0 {
                    return false;
                }
                let next = word(child, perry_rt_sys::json::NEXT);
                if previous.is_null() {
                    set_word(object, perry_rt_sys::json::FIRST, next);
                } else {
                    set_word(previous, perry_rt_sys::json::NEXT, next);
                }
                if next == 0 {
                    set_word(object, 8, address(previous));
                }
                set_word(object, MEMBER_COUNT, word(object, MEMBER_COUNT) - 1);
                set_word(object, CANONICAL, 0);
            } else {
                previous = child;
            }
        }
    }
    true
}
