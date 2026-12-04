use super::*;
use core::ptr::{NonNull, null_mut};
use core::sync::atomic::{AtomicPtr, Ordering::Relaxed};
pub(super) use perry_rt_sys::json::object::{Key, Name};
use perry_rt_sys::json::{
    PROTOTYPE_OFFSET, keys,
    member::{self, ACCESSOR, ENUMERABLE, NATIVE_FIELD, PERMANENT, READ_ONLY},
    object::{self, Member},
};

/// A resolved property's data or accessor slot and its descriptor flags.
#[derive(Clone, Copy)]
pub(super) struct Entry {
    slot: Json,
    pub(super) attributes: u32,
}

impl Entry {
    fn descriptor_attributes(self, owner: Json) -> u32 {
        if crate::weak::is_frozen(owner) || tag(owner) == STRING {
            self.attributes | READ_ONLY | PERMANENT
        } else {
            self.attributes
        }
    }

    pub(super) fn member(object: Json, member: Member) -> Self {
        unsafe {
            Self {
                slot: object::slot(object, member),
                attributes: object::attributes(object, member),
            }
        }
    }

    /// The stored value; for an accessor, its getter.
    pub(super) fn data(self) -> Json {
        data(self.slot)
    }

    fn setter(self) -> Json {
        setter(self.slot)
    }

    /// The value as a property read sees it: absent and `undefined` read as null.
    pub(super) fn value(self) -> Json {
        member_value(self.slot)
    }
}

/// The member of a property object named `key`.
pub(super) fn own(object: Json, name: Name) -> Option<Member> {
    (tag(object) == OBJECT)
        .then(|| unsafe { object::find(object, name) })
        .flatten()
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

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_object_to_string(value: Json) -> *mut u8 {
    if is_object(value) && brand(value) == b"Object" {
        return from_static(static_text!("[object Object]"));
    }
    perry_rt_sys::raise_static!(TYPE_ERROR, "toString is unavailable for this receiver");
    null_mut()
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
    let result = object::new_object(null_mut());
    put_member(registry, string_node(name), result, 0);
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
        if unsafe { word(value, function::CONSTRUCTIBLE) } != 0 {
            let proto = builtin_prototype(string_bytes(name));
            std_json_define(value, keys::PROTOTYPE.node(), proto, null_mut(), PERMANENT);
            put_member(proto, keys::CONSTRUCTOR.node(), value, 0);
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
    prototype_from_storage(value, property_storage(value, false))
}

fn prototype_slot(value: Json, storage: Json) -> Option<*mut u32> {
    if !storage.is_null() {
        return Some(unsafe { storage.add(PROTOTYPE_OFFSET).cast() });
    }
    view::native_schema(value, &[descriptor::JSON_BYTES])?;
    let bytes: *mut perry_rt_sys::Bytes = unsafe { pointer(value, 8).cast() };
    Some(unsafe { &raw mut (*bytes).prototype })
}

fn prototype_from_storage(value: Json, storage: Json) -> Json {
    prototype_slot(value, storage)
        .and_then(|slot| NonNull::new(node(unsafe { *slot })))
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
    let Some(slot) = prototype_slot(value, storage(value)) else {
        return value;
    };
    if ancestors(parent).any(|p| identity(p) == identity(value)) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cyclic prototype");
        return value;
    }
    unsafe { *slot = address(parent) };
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

use object::new_object;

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

/// A slot's value; for an accessor pair, its getter.
#[unsafe(export_name = "std_json_data")]
pub(super) extern "C" fn data(slot: Json) -> Json {
    if tag(slot) == MEMBER {
        unsafe { pointer(slot, member::VALUE) }
    } else {
        slot
    }
}

/// An accessor pair's setter, or null.
fn setter(slot: Json) -> Json {
    if tag(slot) == MEMBER {
        unsafe { pointer(slot, member::SETTER) }
    } else {
        null_mut()
    }
}

pub(super) fn materialized(data: Json) -> Json {
    NonNull::new(data).map_or_else(|| new_node(UNDEFINED), NonNull::as_ptr)
}

/// Define `key` on `object` with `flags`, replacing an existing member in its position.
pub(super) fn put_member(object: Json, key: Json, value: Json, flags: u32) {
    let prior = unsafe { object::find(object, Name::of(key)) };
    store(object, prior, key, value, null_mut(), flags);
}

/// Store a member's value, or for an accessor its getter and setter, with `flags`.
fn store(object: Json, prior: Option<Member>, key: Json, value: Json, setter: Json, flags: u32) {
    let slot = if flags & ACCESSOR != 0 {
        let pair = new_node(MEMBER);
        unsafe {
            set_word(pair, member::VALUE, address(value));
            set_word(pair, member::SETTER, address(setter));
        }
        pair
    } else {
        value
    };
    unsafe { object::put(object, prior, key, flags, slot) }
}

/// Store a reflective write to `owner`. A declared field of a typed record keeps its value in
/// its native slot, where compiled reads find it, and its member stays `NATIVE_FIELD`.
fn store_own(
    owner: Json,
    (object, key, prior): (Json, Json, Option<Member>),
    value: Json,
    setter: Json,
    flags: u32,
) {
    let Some(index) = view::declared_field(owner, key) else {
        return store(object, prior, key, value, setter, flags);
    };
    if flags & ACCESSOR != 0 {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot define an accessor for a declared field");
    } else if flags & NATIVE_FIELD == 0 && !view::store_field(owner, index, value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid value for a declared field");
    } else {
        let (undefined, flags) = (new_node(UNDEFINED), flags | NATIVE_FIELD);
        store(object, prior, key, undefined, null_mut(), flags);
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_check_writable_field(record: Json, name: *mut u8) {
    let graph = unsafe { pointer(record, perry_rt_sys::layout::record::JSON as usize) };
    if !graph.is_null()
        && member_entry(graph, unsafe { crate::runtime::bytes(name) })
            .is_some_and(|entry| entry.attributes & READ_ONLY != 0)
    {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot write property");
    }
}

fn destination(value: Json, key: Json) -> Option<(Json, Json, Option<Member>)> {
    let key = unsafe { std_json_property_key(key) };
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
    Some((object, key, own(object, unsafe { Name::of(key) })))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_define(
    value: Json,
    key: Json,
    data: Json,
    setter: Json,
    flags: u32,
) {
    let Some(place @ (object, _, prior)) = destination(value, key) else {
        return;
    };
    let entry = prior.map(|member| Entry::member(object, member));
    let merge = entry.is_some_and(|entry| flags & entry.attributes & ACCESSOR != 0);
    let preserve = |value: Json, stored: fn(Entry) -> Json| match entry {
        Some(entry) if merge && value.is_null() => stored(entry),
        _ => value,
    };
    let getter = preserve(data, Entry::data);
    let setter = preserve(setter, Entry::setter);
    store_own(value, place, getter, setter, flags);
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_define_property(object: Json, key: Json, desc: Json) -> Json {
    let Some(place @ (target, _, prior)) = destination(object, key) else {
        return object;
    };
    if !checked(desc) {
        return object;
    }
    let field = |name| lookup(desc, Key::String(name).into(), true).map(Entry::value);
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
    let entry = prior.map(|member| Entry::member(target, member));
    let mut attributes = entry.map_or(READ_ONLY | PERMANENT, |entry| entry.attributes);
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
    let was_accessor = entry.is_some_and(|entry| entry.attributes & ACCESSOR != 0);
    let is_accessor = defines_accessor || was_accessor && value.is_none() && writable.is_none();
    let prior_value = match entry {
        Some(entry) if was_accessor == is_accessor => entry.value(),
        _ => null_mut(),
    };
    if defines_accessor || value.is_some() {
        attributes &= !NATIVE_FIELD;
    }
    let (data, setter) = if is_accessor {
        attributes |= ACCESSOR;
        (
            get.unwrap_or(prior_value),
            set.unwrap_or_else(|| entry.map_or(null_mut(), |entry| member_value(entry.setter()))),
        )
    } else {
        attributes &= !ACCESSOR;
        (value.unwrap_or(prior_value), null_mut())
    };
    store_own(object, place, data, setter, attributes);
    object
}

/// A present property can hold the null pointer used to represent undefined.
pub(super) fn lookup(value: Json, name: Name, inherited: bool) -> Option<Entry> {
    find_property(value, name, inherited).map(|(_, entry)| entry)
}

fn find_property(mut value: Json, name: Name, inherited: bool) -> Option<(Json, Entry)> {
    if !checked(value) {
        return None;
    }
    while !matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        let native = tag(value) == VIEW;
        let function_field =
            tag(value) == FUNCTION && matches!(name.key(), Key::String(b"length" | b"prototype"));
        let storage = property_storage(value, function_field);
        let mut attributes = ENUMERABLE;
        if let Some(member) = own(storage, name) {
            let entry = Entry::member(storage, member);
            if tag(entry.slot) != ABSENT {
                if !native || entry.attributes & NATIVE_FIELD == 0 {
                    return Some((value, entry));
                }
                attributes = entry.attributes;
            }
        }
        if let Key::String(bytes) = name.key()
            && let Some(slot) = builtin_property(value, bytes)
        {
            return Some((value, Entry { slot, attributes }));
        }
        if !inherited {
            break;
        }
        value = prototype_from_storage(value, storage);
    }
    None
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_property_key(key: Json) -> Json {
    if matches!(tag(key), STRING | SYMBOL) {
        key
    } else {
        reflection::std_json_display(key)
    }
}

fn key_from(value: Json) -> Name<'static> {
    unsafe { Name::of(std_json_property_key(value)) }
}

enum Write {
    Stored,
    Rejected,
    Setter(Json),
}

fn set_property(target: Json, key: Json, value: Json, receiver: Json) -> Write {
    let key = unsafe { std_json_property_key(key) };
    let name = unsafe { Name::of(key) };
    if let Some((owner, entry)) = find_property(target, name, true) {
        if entry.attributes & ACCESSOR != 0 {
            return if member_value(entry.setter()).is_null() {
                Write::Rejected
            } else {
                Write::Setter(entry.slot)
            };
        }
        if entry.descriptor_attributes(owner) & READ_ONLY != 0 {
            return Write::Rejected;
        }
    }
    if !std_json_is_extensible(receiver)
        || target != receiver
            && lookup(receiver, name, false)
                .is_some_and(|entry| entry.attributes & (ACCESSOR | READ_ONLY) != 0)
    {
        return Write::Rejected;
    }
    if tag(receiver) == ARRAY
        && let Key::String(name) = name.key()
        && let Some(index) = array_index(name)
    {
        unsafe { object::set_element(receiver, index, element_value(value)) };
    } else if let Some(place @ (object, _, prior)) = destination(receiver, key) {
        let attributes = prior.map_or(ENUMERABLE, |member| unsafe {
            object::attributes(object, member) & !NATIVE_FIELD
        });
        store_own(receiver, place, value, null_mut(), attributes);
    }
    Write::Stored
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_property_write(
    object: Json,
    key: Json,
    value: Json,
    resolve: bool,
) -> Json {
    match set_property(object, key, value, object) {
        Write::Stored => {}
        Write::Setter(pair) if resolve => return pair,
        _ => perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot write property"),
    }
    value
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_reflect_set(
    target: Json,
    key: Json,
    value: Json,
    receiver: Json,
) -> Json {
    if !is_object(target) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Reflect.set target must be an object");
        return null_mut();
    }
    match set_property(target, key, value, receiver) {
        Write::Stored => object::boolean(true),
        Write::Rejected => object::boolean(false),
        Write::Setter(pair) => pair,
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_property_read(value: Json, key: Json, resolve: bool) -> Json {
    read(value, key_from(key), resolve)
}

pub(super) fn read(value: Json, name: Name, resolve: bool) -> Json {
    if matches!(name.key(), Key::String(b"description")) && tag(value) == SYMBOL {
        let text = reflection::std_symbol_description(value);
        return NonNull::new(text).map_or(null_mut(), |s| s.as_ptr());
    }
    match lookup(value, name, true) {
        Some(entry) if entry.attributes & ACCESSOR == 0 => entry.value(),
        Some(entry) if resolve => {
            let pair = entry.slot;
            if accessor(pair, false).is_null() {
                null_mut()
            } else {
                pair
            }
        }
        _ => null_mut(),
    }
}

/// The getter (or with `write`, the setter) of an accessor pair a resolved access returned.
#[unsafe(export_name = "std_json_accessor")]
pub(crate) extern "C" fn accessor(pair: Json, write: bool) -> Json {
    if tag(pair) != MEMBER {
        return null_mut();
    }
    member_value(if write { setter(pair) } else { data(pair) })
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
        put_member(result, key, std_json_descriptor(value, key), ENUMERABLE);
    }
    result
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_descriptor(value: Json, key: Json) -> Json {
    let name = key_from(key);
    let Some(entry) = lookup(value, name, false) else {
        return null_mut();
    };
    let mut attrs = entry.descriptor_attributes(value);
    if matches!(name.key(), Key::String(b"length"))
        && (view::array_length(value).is_some() || unsafe { word(value, 0) } == STRING)
    {
        attrs = (attrs & !ENUMERABLE) | PERMANENT;
    }
    let result = new_node(OBJECT);
    let write = |key: &'static perry_rt_sys::json::StaticKey, v| {
        put_member(result, key.node(), v, ENUMERABLE)
    };
    let boolean = |test| scalar_node(BOOLEAN, u32::from(test));
    write(&keys::ENUMERABLE, boolean(attrs & ENUMERABLE != 0));
    write(&keys::CONFIGURABLE, boolean(attrs & PERMANENT == 0));
    if attrs & ACCESSOR != 0 {
        write(&keys::GET, entry.value());
        write(&keys::SET, member_value(entry.setter()));
    } else {
        write(&keys::VALUE, entry.value());
        write(&keys::WRITABLE, boolean(attrs & READ_ONLY == 0));
    }
    result
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_enumerable_property(object: Json, key: Json) -> bool {
    lookup(object, key_from(key), false).is_some_and(|entry| entry.attributes & ENUMERABLE != 0)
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
        && let Key::String(name) = key.key()
    {
        if name == b"length" {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot delete property 'length' of an array");
            return false;
        }
        if let Some(index) = array_index(name).filter(|i| *i < len) {
            unsafe {
                if word(value, 0) == ARRAY {
                    object::set_element(value, index, object::hole());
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
    if let Some(member) = own(object, key) {
        if unsafe { object::attributes(object, member) } & PERMANENT != 0 {
            return false;
        }
        unsafe { object::remove(object, member) };
    }
    true
}
