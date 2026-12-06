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

pub(super) fn existing_storage(value: Json) -> Json {
    property_storage(value, false)
}

fn property_storage(value: Json, create: bool) -> Json {
    unsafe {
        match tag(value) {
            OBJECT => value,
            ARRAY => object::array_properties(value, create),
            EXCEPTION | ITERATOR => pointer(value, 16),
            FUNCTION if create => reflection::function_properties(value, null_mut()),
            FUNCTION => pointer(value, function::PROPERTIES),
            VIEW => view::storage(value, create),
            _ => null_mut(),
        }
    }
}

static REGISTRY: AtomicPtr<u8> = AtomicPtr::new(null_mut());
static TO_STRING_TAG: AtomicPtr<u8> = AtomicPtr::new(null_mut());

/// The class name of `value`. Not inlined: each inlined copy of its name table lands in the
/// data section, which every program copies whole.
#[inline(never)]
pub(super) fn brand(value: Json) -> &'static [u8] {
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

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_object_to_string(value: Json) -> *mut u8 {
    if is_object(value) {
        #[cfg(not(feature = "own-array-elements"))]
        {
            let sym = TO_STRING_TAG.load(Relaxed);
            if !sym.is_null() {
                let name = Name::from(Key::Symbol(unsafe { word(sym, 8) }));
                for holder in ancestors(value) {
                    let storage = property_storage(holder, false);
                    if let Some(member) = own(storage, name) {
                        let entry = Entry::member(storage, member);
                        if entry.attributes & ACCESSOR == 0 {
                            let tag_val = entry.value();
                            if tag(tag_val) == STRING {
                                const OBJECT_TAG: &[u8] = b"[object Object]";
                                let mut text = crate::runtime::Buffer::new();
                                text.extend_from_slice(&OBJECT_TAG[..8]);
                                text.extend_from_slice(string_bytes(tag_val));
                                text.push(OBJECT_TAG[14]);
                                return unsafe { text.into_string() };
                            }
                        }
                        break;
                    }
                }
            }
        }
        if brand(value) == b"Object" {
            return from_static(static_text!("[object Object]"));
        }
    }
    perry_rt_sys::raise_static!(TYPE_ERROR, "toString is unavailable for this receiver");
    null_mut()
}

/// Whether `value`'s prototype is `null`, as `Object.create(null)` sets it.
pub(super) fn has_null_prototype(value: Json) -> bool {
    let storage = property_storage(value, false);
    !storage.is_null() && tag(unsafe { pointer(storage, PROTOTYPE_OFFSET) }) == NULL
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

fn prototype(value: Json) -> Json {
    if matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        return null_mut();
    }
    prototype_from_storage(value, property_storage(value, false))
}

fn prototype_from_storage(value: Json, storage: Json) -> Json {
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
pub(super) fn inherited_element(_array: Json, _index: u32) -> Json {
    null_mut()
}

#[cfg(not(feature = "own-array-elements"))]
pub(super) fn inherited_element(array: Json, index: u32) -> Json {
    if view::bytes_length(array).is_some() {
        return null_mut();
    }
    let mut digits = [0; 66];
    let name = Name::from(Key::String(index_digits(index, &mut digits)));
    for holder in ancestors(prototype(array)) {
        if let Some(len) = view::bytes_length(holder) {
            return if index < len {
                view::own_element(holder, index).unwrap_or(null_mut())
            } else {
                null_mut()
            };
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
    if !is_object(object) {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DefinePropertiesTarget));
        return object;
    }
    let keys = own_keys(descriptors, Keys::EnumerableProperties);
    let descriptor = |key| Descriptor::read(std_json_property_read(descriptors, key, false));
    // ToPropertyDescriptor of every descriptor precedes the first definition.
    if keys.values().all(|key| descriptor(key).is_some()) {
        for key in keys.values() {
            if !descriptor(key).is_some_and(|desc| define(object, key, &desc)) {
                break;
            }
        }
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

/// Store a reflective write to `owner`; false after a raise. A declared field of a typed record
/// keeps its value in its native slot, where compiled reads find it, and its member stays
/// `NATIVE_FIELD`.
fn store_own(
    owner: Json,
    (object, key, prior): (Json, Json, Option<Member>),
    value: Json,
    setter: Json,
    flags: u32,
) -> bool {
    let Some(index) = view::declared_field(owner, key) else {
        store(object, prior, key, value, setter, flags);
        return true;
    };
    if flags & (ACCESSOR | READ_ONLY) != 0 {
        perry_rt_sys::raise_static!(
            TYPE_ERROR,
            "Cannot define a read-only or accessor declared field"
        );
        false
    } else if flags & NATIVE_FIELD == 0 && !view::store_field(owner, index, value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid value for a declared field");
        false
    } else {
        let (undefined, flags) = (new_node(UNDEFINED), flags | NATIVE_FIELD);
        store(object, prior, key, undefined, null_mut(), flags);
        true
    }
}

/// The property object of `value` and its own member named `name`, if writable at all.
fn target(value: Json, name: Name) -> Option<(Json, Option<Member>)> {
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
    Some((object, own(object, name)))
}

fn destination(value: Json, key: Json) -> Option<(Json, Json, Option<Member>)> {
    let key = unsafe { std_json_property_key(key) };
    let (object, prior) = target(value, key_from(key))?;
    Some((object, key, prior))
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

/// How a byte view resolves a property key, per CanonicalNumericIndexString.
#[derive(Clone, Copy)]
enum ElementKey {
    /// An element below the view's length.
    Element(u32),
    /// A numeric key that names no element, such as "-1", "-0", "1.5" or an index past the end:
    /// a write is ignored and a definition is rejected.
    Invalid,
    /// An ordinary property name.
    Property,
}

/// The element `key` names on a byte view of `length` elements.
fn element_key(key: Name, length: u32) -> ElementKey {
    let Key::String(name) = key.key() else {
        return ElementKey::Property;
    };
    if let Some(index) = array_index(name) {
        return if index < length {
            ElementKey::Element(index)
        } else {
            ElementKey::Invalid
        };
    }
    // Only a digit, a minus sign, "Infinity" or "NaN" starts a number's string form.
    if !matches!(name.first(), Some(b'0'..=b'9' | b'-' | b'I' | b'N')) {
        return ElementKey::Property;
    }
    let mut text = [0; 40];
    // A JSON string node is its string header; a name made from bytes alone gets one.
    let node = NonNull::new(key.node()).map_or_else(|| super::string_node(name), NonNull::as_ptr);
    let written = crate::runtime::number_format(unsafe { std_string_to_number(node) }, &mut text);
    if name == b"-0" || text.get(..written) == Some(name) {
        ElementKey::Invalid
    } else {
        ElementKey::Property
    }
}

/// The fields of a property descriptor, which ToPropertyDescriptor reads in this order.
#[derive(Clone, Copy)]
struct Descriptor {
    enumerable: Option<Json>,
    configurable: Option<Json>,
    value: Option<Json>,
    writable: Option<Json>,
    get: Option<Json>,
    set: Option<Json>,
}

impl Descriptor {
    /// ToPropertyDescriptor of `desc`: its fields and Node's checks; `None` once a check has
    /// raised. The runtime cannot call a getter, so a field that one holds raises a TypeError.
    fn read(desc: Json) -> Option<Self> {
        if !is_object(desc) {
            raise_with_value(Message::DescriptorObject, desc);
            return None;
        }
        let mut getter = false;
        let mut field = |name| {
            let entry = lookup(desc, Key::String(name).into());
            getter |= entry.is_some_and(|entry| entry.attributes & ACCESSOR != 0);
            entry.map(Entry::value)
        };
        let fields = Self {
            enumerable: field(b"enumerable"),
            configurable: field(b"configurable"),
            value: field(b"value"),
            writable: field(b"writable"),
            get: field(b"get"),
            set: field(b"set"),
        };
        if getter {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DescriptorGetter));
            return None;
        }
        for (field, message) in [
            (fields.get, Message::GetterFunction),
            (fields.set, Message::SetterFunction),
        ] {
            if let Some(function) = field
                && !function.is_null()
                && tag(function) != FUNCTION
            {
                raise_with_value(message, function);
                return None;
            }
        }
        if (fields.get.is_some() || fields.set.is_some())
            && (fields.value.is_some() || fields.writable.is_some())
        {
            let name = crate::runtime::Buffer::join([b"#<".as_slice(), brand(desc), b">"], b"");
            raise_with(Message::AccessorAndValue, name.as_slice());
            return None;
        }
        Some(fields)
    }
}

/// Raise a TypeError whose message is `message` followed by `detail`.
fn raise_with(message: Message, detail: &[u8]) {
    let prefix = messages::text(message).as_str().as_bytes();
    let text = crate::runtime::Buffer::join([prefix, detail], b"");
    // SAFETY: a fixed prefix and UTF-8 detail.
    perry_rt_sys::raise_string(TYPE_ERROR, unsafe { text.into_string() });
}

/// Raise `message` followed by the string conversion of `value`.
fn raise_with_value(message: Message, value: Json) {
    let text = reflection::std_json_display(value);
    raise_with(message, unsafe { crate::runtime::bytes(text) });
}

/// Whether a descriptor field is present and false.
fn fixed(field: Option<Json>) -> bool {
    field.is_some_and(|flag| std_json_truthy(flag) == 0)
}

/// [[DefineOwnProperty]] of a byte view element: only a writable, enumerable and configurable
/// data property, whose value converts as an element write does. False after a raise.
fn define_element(object: Json, name: &[u8], element: ElementKey, desc: &Descriptor) -> bool {
    let ElementKey::Element(index) = element else {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::InvalidTypedArrayIndex));
        return false;
    };
    if desc.get.is_some()
        || desc.set.is_some()
        || fixed(desc.configurable)
        || fixed(desc.enumerable)
        || fixed(desc.writable)
    {
        raise_with(Message::RedefineProperty, name);
        return false;
    }
    if let Some(value) = desc.value {
        let Some(number) = to_number(value) else {
            return false;
        };
        let bytes = unsafe { pointer(object, 8) };
        crate::bytes::std_bytes_set(bytes, f64::from(index), number);
    }
    true
}

/// A property of an array that its elements hold.
#[derive(Clone, Copy)]
enum ArrayKey {
    Element(u32),
    Length,
}

fn array_key(name: &[u8]) -> Option<ArrayKey> {
    if name == b"length" {
        Some(ArrayKey::Length)
    } else {
        array_index(name).map(ArrayKey::Element)
    }
}

/// Define an array element or the length. Both stay writable, enumerable (an element) and
/// configurable data properties, so another descriptor raises; false after a raise.
fn define_array(array: Json, name: &[u8], key: ArrayKey, desc: &Descriptor) -> bool {
    let element = matches!(key, ArrayKey::Element(_));
    if desc.get.is_some()
        || desc.set.is_some()
        || fixed(desc.writable)
        || element && (fixed(desc.configurable) || fixed(desc.enumerable))
    {
        raise_with(Message::ArrayAttributes, name);
        return false;
    }
    match (desc.value, key) {
        (Some(value), _) => write_array(array, key, value),
        // An element defined without a value holds undefined.
        (None, ArrayKey::Element(index)) if index >= unsafe { object::length(array) } => {
            write_array(array, key, null_mut())
        }
        (None, _) => true,
    }
}

/// Write an array element or, as ArraySetLength does, the length; false after a raise.
fn write_array(array: Json, key: ArrayKey, value: Json) -> bool {
    if crate::weak::is_frozen(array) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot write a frozen property");
        return false;
    }
    match key {
        ArrayKey::Element(index) => unsafe {
            object::set_element(array, index, element_value(value))
        },
        ArrayKey::Length => {
            let Some(number) = to_number(value) else {
                return false;
            };
            let length = number as u32;
            if f64::from(length) != number {
                perry_rt_sys::raise_static!(crate::runtime::RANGE_ERROR, "Invalid array length");
                return false;
            }
            unsafe { object::set_length(array, length) };
        }
    }
    true
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_define_property(object: Json, key: Json, desc: Json) -> Json {
    if !is_object(object) {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DefinePropertyTarget));
    } else if let Some(desc) = Descriptor::read(desc) {
        define(object, key, &desc);
    }
    object
}

/// DefinePropertyOrThrow of a checked descriptor; false after a raise.
fn define(object: Json, key: Json, desc: &Descriptor) -> bool {
    if tag(object) == ARRAY
        && let name = key_from(key)
        && let Key::String(text) = name.key()
        && let Some(element) = array_key(text)
    {
        return define_array(object, text, element, desc);
    }
    if let Some(length) = view::bytes_length(object)
        && let name = key_from(key)
        && let Key::String(text) = name.key()
        && let element @ (ElementKey::Element(_) | ElementKey::Invalid) = element_key(name, length)
    {
        return define_element(object, text, element, desc);
    }
    let Some(place @ (target, _, prior)) = destination(object, key) else {
        return false;
    };
    let Descriptor {
        enumerable,
        configurable,
        value,
        writable,
        get,
        set,
    } = *desc;
    let defines_accessor = get.is_some() || set.is_some();
    let entry = prior.map(|member| Entry::member(target, member));
    let mut attributes = entry.map_or(READ_ONLY | PERMANENT, |entry| entry.attributes);
    for (field, flag, invert) in [
        (enumerable, ENUMERABLE, false),
        (configurable, PERMANENT, true),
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
    store_own(object, place, data, setter, attributes)
}

/// The property `name` of `value` or of its nearest prototype that has one.
/// A present property can hold the null pointer used to represent undefined.
pub(super) fn lookup(mut value: Json, name: Name) -> Option<Entry> {
    if !checked(value) {
        return None;
    }
    while !matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        if let Some(entry) = own_entry(value, name) {
            return Some(entry);
        }
        // A byte view's numeric keys name only its elements, so no prototype holds them.
        if let Some(length) = view::bytes_length(value)
            && !matches!(element_key(name, length), ElementKey::Property)
        {
            return None;
        }
        value = prototype(value);
    }
    None
}

/// The property `name` of `value` itself. Without the prototype walk, a caller that reads only
/// own properties links no prototype code.
pub(super) fn own_entry(value: Json, name: Name) -> Option<Entry> {
    if !checked(value) {
        return None;
    }
    let native = tag(value) == VIEW;
    let function_field = tag(value) == FUNCTION
        && matches!(name.key(), Key::String(b"length" | b"name" | b"prototype"));
    let storage = property_storage(value, function_field);
    let mut attributes = ENUMERABLE;
    if let Some(member) = own(storage, name) {
        let entry = Entry::member(storage, member);
        if tag(entry.slot) != ABSENT {
            if !native || entry.attributes & NATIVE_FIELD == 0 {
                return Some(entry);
            }
            attributes = entry.attributes;
        }
    }
    if let Key::String(bytes) = name.key()
        && let Some(value) = builtin_property(value, bytes)
    {
        return Some(Entry {
            slot: value,
            attributes,
        });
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

pub(super) fn key_from(value: Json) -> Name<'static> {
    unsafe { Name::of(std_json_property_key(value)) }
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
    if let Some(entry) = lookup(object, name)
        && entry.attributes & (READ_ONLY | ACCESSOR) != 0
    {
        if resolve && entry.attributes & ACCESSOR != 0 && !member_value(entry.setter()).is_null() {
            return entry.slot;
        }
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot write property");
        return value;
    }
    if tag(object) == ARRAY
        && let Key::String(name) = name.key()
        && let Some(element) = array_key(name)
    {
        write_array(object, element, value);
    } else if let Some(length) = view::bytes_length(object)
        && let element @ (ElementKey::Element(_) | ElementKey::Invalid) = element_key(name, length)
    {
        // The value converts before the key is checked, so a BigInt throws at any key.
        if let Some(number) = to_number(value)
            && let ElementKey::Element(index) = element
        {
            let bytes = unsafe { pointer(object, 8) };
            crate::bytes::std_bytes_set(bytes, f64::from(index), number);
        }
    } else if let Some(place @ (target, _, prior)) = destination(object, key) {
        let attributes = prior.map_or(ENUMERABLE, |member| unsafe {
            object::attributes(target, member) & !NATIVE_FIELD
        });
        store_own(object, place, value, null_mut(), attributes);
    }
    value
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
    match lookup(value, name) {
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
    let name = key_from(key);
    if inherited {
        lookup(value, name)
    } else {
        own_entry(value, name)
    }
    .is_some()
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
    let Some(entry) = own_entry(value, name) else {
        return null_mut();
    };
    let mut attrs = entry.attributes;
    if crate::weak::is_frozen(value) || unsafe { word(value, 0) } == STRING {
        attrs |= READ_ONLY | PERMANENT;
    }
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
    own_entry(object, key_from(key)).is_some_and(|entry| entry.attributes & ENUMERABLE != 0)
}

/// The `delete` operator. Modules are strict code, where deleting a non-configurable property
/// throws.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_delete(value: Json, key: Json) -> bool {
    if !checked(value) {
        return false;
    }
    let key = key_from(key);
    let undeletable = || {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DeleteProperty));
        false
    };
    if crate::weak::is_frozen(value) {
        return own_entry(value, key).is_none() || undeletable();
    }
    if let Some(length) = view::bytes_length(value)
        && let ElementKey::Element(_) = element_key(key, length)
    {
        return undeletable();
    }
    if let Some(len) = view::array_length(value)
        && let Key::String(name) = key.key()
    {
        if name == b"length" {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot delete property 'length' of an array");
            return false;
        }
        if let Some(index) = array_index(name) {
            if index < len {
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
    }
    let object = storage(value);
    if let Some(member) = own(object, key) {
        if unsafe { object::attributes(object, member) } & PERMANENT != 0 {
            return undeletable();
        }
        unsafe { object::remove(object, member) };
    }
    true
}
