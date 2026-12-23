mod attributes;
mod define;
mod prototypes;
pub(super) mod read;

use super::*;
use crate::weak::Integrity;
use core::ptr::{NonNull, null_mut};
use define::property_integrity;
pub(super) use perry_rt_sys::json::object::Name;
use perry_rt_sys::json::{
    ARRAY_PROTOTYPE, INTRINSIC, NODE_FLAGS, PROTOTYPE_OFFSET, keys,
    member::{self, ACCESSOR, ENUMERABLE, NATIVE_FIELD, PERMANENT, PRIVATE, READ_ONLY},
    object::{self, Member},
};
pub(super) use prototypes::{
    ancestors, has_null_prototype, inherit_typed_array_prototype, inherited_element,
    object_to_string,
};
use prototypes::{builtin_prototype, prototype_value};
use view::ArrayValue;

pub(crate) use read::{ERROR_STACK, Entry, Json, Read};
use read::{Lookup, Memory};

struct Store;

impl<'a> Memory<Name<'a>> for Store {
    fn tag(&self, value: Json) -> u32 {
        tag(value)
    }
    fn payload(&self, slot: Json, write: bool) -> Json {
        // SAFETY: part and accessor ask only for slots tagged MEMBER.
        unsafe { pointer(slot, if write { member::SETTER } else { member::VALUE }) }
    }
    fn key_from(&self, key: Json) -> Name<'a> {
        key_from(key)
    }
    fn named<const L: usize>(&self, name: Name, text: &[u8; L]) -> bool {
        name.bytes() == Some(text)
    }
    fn find(&self, storage: Json, name: Name) -> Option<Entry> {
        own(storage, name).map(|member| Entry::member(storage, member))
    }
    fn storage(&self, value: Json) -> Json {
        existing_storage(value)
    }
    fn fields(&self, value: Json) -> Json {
        reflection::function_properties(value, null_mut())
    }
    fn builtin(&self, value: Json, name: Name) -> Option<Json> {
        builtin_property(value, name.bytes()?)
    }
    #[inline(never)]
    fn indexed(&self, value: Json, name: Name) -> bool {
        view::typed_elements(value).is_some() && !matches!(element_key(name), ElementKey::Property)
    }
    fn link(&self, value: Json) -> Option<Json> {
        prototypes::explicit_prototype(value)
    }
    fn intrinsic_parent(&self, value: Json) -> Json {
        prototypes::default_prototype(value)
    }
    fn key_error(&mut self, _value: Json, base: &str, write: bool) {
        let prefix: &[u8] = if write {
            messages::text(Message::SetProperties).as_str().as_bytes()
        } else {
            b"Cannot read properties of "
        };
        let text = crate::runtime::Buffer::join([prefix, base.as_bytes()], b"");
        // SAFETY: Both parts are UTF-8 strings.
        perry_rt_sys::raise_string(TYPE_ERROR, unsafe { text.into_string() });
    }
    fn checked(&mut self, value: Json, name: Name) -> bool {
        checked(value, Access::Read(name))
    }
    fn description(&self, value: Json) -> Json {
        symbols::std_symbol_description(value)
    }
    fn error_stack(&self, holder: Json, entry: Entry) -> Json {
        entry.error_stack(holder)
    }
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

    /// The getter and setter of an accessor, or of an override member ([is_override]) once
    /// [install_overrides] gave it a pair, which its slot holds after its value.
    fn accessors(self) -> Option<(Json, Json)> {
        if self.is_error_stack() {
            return super::stack_accessors();
        }
        if !self.is_data() {
            return Some((self.value(), member_value(self.setter())));
        }
        let pair = self.setter();
        (tag(pair) == MEMBER).then(|| (member_value(pair), member_value(setter(pair))))
    }
}

impl Entry {
    /// The value of the `stack` accessor of the error `holder`: its stored value, which the
    /// first read formats as Node does from the error's current name and message, without
    /// frames.
    fn error_stack(self, holder: Json) -> Json {
        let stored = data(self.slot);
        if !stored.is_null() {
            return member_value(stored);
        }
        let stack = crate::exception::format_stack(holder);
        if !stack.is_null() {
            // SAFETY: an accessor's slot is a `MEMBER` pair.
            unsafe { set_word(self.slot, member::VALUE, address(stack)) };
        }
        stack
    }

    /// Stores `value` as the stack of an error, as its setter does, even when the error is
    /// frozen.
    fn set_error_stack(self, value: Json) {
        // SAFETY: an accessor's slot is a `MEMBER` pair.
        unsafe { set_word(self.slot, member::VALUE, address(materialized(value))) };
    }
}

/// Whether an own property of `holder` with [own_attributes] `attributes` is a configurable data
/// property of a built-in prototype, which `node --frozen-intrinsics` shows as a getter and a
/// setter. Reads keep the value; definitions, descriptors and writes through an inheriting
/// object follow the pair.
fn is_override(holder: Json, attributes: u32) -> bool {
    // SAFETY: an `OBJECT` or `FUNCTION` has a flags word.
    matches!(tag(holder), OBJECT | FUNCTION)
        && unsafe { word(holder, NODE_FLAGS) } & INTRINSIC != 0
        && attributes & (ACCESSOR | PERMANENT) == 0
}

/// Gives each override member that `overrides` lists, as prototype, key, getter and setter, its
/// pair, which its slot holds after its value. As in Node, the getter has a fixed `value`
/// property, and both functions are frozen with their prototype objects. `runtime.ts` makes the
/// list before the built-ins are frozen.
pub(super) fn install_overrides(overrides: Json) {
    let Some(count) = view::array_length(overrides) else {
        return;
    };
    for at in (0..count).step_by(4) {
        let item = |offset| view::own_element(overrides, at + offset);
        let [Some(holder), Some(key), Some(getter), Some(setter)] = [0, 1, 2, 3].map(item) else {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid built-in override list");
            return;
        };
        let holder = storage(holder);
        // SAFETY: the list holds each override member's key as `std_json_override_members` read it.
        let Some(member) = own(holder, unsafe { Name::of(key) }) else {
            perry_rt_sys::raise_static!(TYPE_ERROR, "A built-in override names no property");
            return;
        };
        let entry = Entry::member(holder, member);
        let getter_properties = storage(getter);
        put_member(
            getter_properties,
            keys::VALUE.node(),
            entry.data(),
            READ_ONLY | PERMANENT,
        );
        for function in [getter, setter] {
            // Materialized, a constructible function's properties hold its prototype object.
            storage(function);
            crate::weak::freeze_node(function);
            prototypes::freeze_members(function, null_mut(), 1);
        }
        let (pair, slot) = (new_node(MEMBER), new_node(MEMBER));
        // SAFETY: two new `MEMBER` nodes, and `member` is an own member of the `OBJECT` `holder`.
        unsafe {
            set_word(pair, member::VALUE, address(getter));
            set_word(pair, member::SETTER, address(setter));
            set_word(slot, member::VALUE, address(entry.data()));
            set_word(slot, member::SETTER, address(pair));
            object::put(holder, Some(member), key, entry.attributes, slot);
        }
    }
}

/// The member of a property object named `key`.
pub(super) fn own(object: Json, name: Name) -> Option<Member> {
    (tag(object) == OBJECT)
        .then(|| unsafe { object::find(object, name) })
        .flatten()
}

pub(super) fn storage(value: Json) -> Json {
    property_storage::<true>(value)
}

pub(super) fn existing_storage(value: Json) -> Json {
    property_storage::<false>(value)
}

fn property_storage<const CREATE: bool>(value: Json) -> Json {
    unsafe {
        match tag(value) {
            OBJECT => value,
            ARRAY => object::array_properties(value, CREATE),
            EXCEPTION => reflection::std_error_view_properties(pointer(value, 8)),
            ITERATOR => pointer(value, 16),
            FUNCTION if CREATE => reflection::function_properties(value, null_mut()),
            FUNCTION => pointer(value, function::PROPERTIES),
            VIEW => view::storage::<CREATE>(value),
            _ => null_mut(),
        }
    }
}

fn generator_prototype(asynchronous: bool) -> Json {
    use perry_rt_sys::builtin::Home;
    let home = if asynchronous {
        Home::AsyncGeneratorPrototype
    } else {
        Home::GeneratorPrototype
    };
    builtin_prototype(home.name().as_bytes())
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_generator_frame(receiver: Json) -> Json {
    private_slot(receiver, ObjectSlot::AsyncGenerator)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_generator_index(receiver: Json) -> f64 {
    if private_slot(receiver, ObjectSlot::Generator).is_null() {
        return 0.0;
    }
    f64::from(unsafe { word(receiver, perry_rt_sys::json::RESUME_INDEX) })
}

/// Arm zero wraps the async driver. A synchronous generator owns its environment directly.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_generator(resume: Json, properties: Json, arm: u32) -> Json {
    let prototype = object_member(properties, b"prototype");
    let prototype = if is_object(prototype) {
        prototype
    } else {
        generator_prototype(arm == 0)
    };
    if arm == 0 {
        return with_slot(prototype, ObjectSlot::AsyncGenerator, resume);
    }
    let owner = with_slot(prototype, ObjectSlot::Generator, resume);
    unsafe {
        set_word(owner, perry_rt_sys::json::RESUME_INDEX, arm);
    }
    owner
}

/// The own properties of a generator function, which its function object and its calls share:
/// those of the function object at `index` ([reflection::own_function_properties]), and a
/// `prototype` that inherits from the corresponding intrinsic.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_generator_properties(index: u32, asynchronous: bool) -> Json {
    let object = reflection::own_function_properties(index);
    let prototype = new_object(generator_prototype(asynchronous));
    put_member(object, keys::PROTOTYPE.node(), prototype, PERMANENT);
    object
}

use object::new_object;

/// A slot's value; for an accessor pair, its getter.
#[unsafe(export_name = "std_json_data")]
pub(super) extern "C" fn data(slot: Json) -> Json {
    Store.part(slot, false)
}

fn setter(slot: Json) -> Json {
    Store.part(slot, true)
}

pub(super) fn member_value(value: Json) -> Json {
    Store.member_value(value)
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
    let Some(index) = view::declared_field(owner, unsafe { Name::of(key) }) else {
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
        raise_invalid_value();
        false
    } else {
        let (undefined, flags) = (new_node(UNDEFINED), flags | NATIVE_FIELD);
        store(object, prior, key, undefined, null_mut(), flags);
        true
    }
}

/// Raises the TypeError for a value that the native slot of a declared field or of a compiled
/// array's element cannot hold.
fn raise_invalid_value() {
    perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid value for a typed field or element");
}

/// The storage that receives a new or changed own property `name` of `value`, with the member
/// that holds it now. None when `value` is frozen, or admits no new property and has none named
/// `name`, after raising `frozen` if there is one: whether a write or a definition adds it.
/// No integrity level restricts `name` where it is a private name, as `private` says.
fn target(
    value: Json,
    name: Name,
    frozen: Option<Message>,
    private: bool,
) -> Option<(Json, Option<Member>)> {
    if !settable(value, name) {
        return None;
    }
    let level = match private {
        true => Integrity::Extensible,
        false => crate::weak::integrity(value),
    };
    let refuse = || {
        if let Some(frozen) = frozen {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(frozen));
        }
        None
    };
    if level == Integrity::Frozen {
        return refuse();
    }
    let object = storage(value);
    if object.is_null() {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::FixedValue));
        return None;
    }
    let prior = own(object, name);
    if prior.is_none() && level != Integrity::Extensible {
        return refuse();
    }
    Some((object, prior))
}

/// Define a property whose `key` is already a `STRING` or `SYMBOL` node.
pub(super) fn define_key(value: Json, key: Json, data: Json, setter: Json, flags: u32) {
    let frozen = Some(Message::DefineNewProperty);
    let private = flags & PRIVATE != 0;
    let Some((object, prior)) = target(value, unsafe { Name::of(key) }, frozen, private) else {
        return;
    };
    let entry = prior.map(|member| Entry::member(object, member));
    let merge = flags & ACCESSOR != 0 && entry.is_some_and(|entry| !entry.is_data());
    if private
        && tag(key) == SYMBOL
        && let Some(entry) = entry
        && (!merge
            || !data.is_null() && !entry.data().is_null()
            || !setter.is_null() && !entry.setter().is_null())
    {
        perry_rt_sys::raise_static!(
            TYPE_ERROR,
            "Cannot initialize a private member twice on the same object"
        );
        return;
    }
    let preserve = |value: Json, stored: fn(Entry) -> Json| match entry {
        Some(entry) if merge && value.is_null() => stored(entry),
        _ => value,
    };
    let getter = preserve(data, Entry::data);
    let setter = preserve(setter, Entry::setter);
    store_own(value, (object, key, prior), getter, setter, flags);
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_define(
    value: Json,
    key: Json,
    data: Json,
    setter: Json,
    flags: u32,
) {
    define_key(
        value,
        unsafe { std_json_property_key(key) },
        data,
        setter,
        flags,
    );
}

/// CanonicalNumericIndexString, independent of the current view bounds.
#[derive(Clone, Copy)]
enum ElementKey {
    Index(u32),
    /// A canonical numeric key that can never be an element, such as "-1", "-0" or "1.5".
    Invalid,
    /// An ordinary property name.
    Property,
}

fn element_key(key: Name) -> ElementKey {
    let Some(name) = key.bytes() else {
        return ElementKey::Property;
    };
    if let Some(index) = array_index(name) {
        return ElementKey::Index(index);
    }
    // Only a digit, a minus sign, "Infinity" or "NaN" starts a number's string form.
    if !matches!(name.first(), Some(b'0'..=b'9' | b'-' | b'I' | b'N')) {
        return ElementKey::Property;
    }
    let mut text = [0; 40];
    // A JSON string node is its string header; a name made from bytes alone gets one.
    let node = NonNull::new(key.node()).map_or_else(|| super::string_node(name), NonNull::as_ptr);
    let written = crate::runtime::number_format(unsafe { std_string_to_number(node) }, &mut text);
    if name == b"-0" || written == name {
        ElementKey::Invalid
    } else {
        ElementKey::Property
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

pub(super) fn index_bytes(mut index: u32, buf: &mut [u8; 10]) -> &[u8] {
    let mut pos = buf.len();
    loop {
        pos -= 1;
        buf[pos] = b'0' + (index % 10) as u8;
        index /= 10;
        if index == 0 {
            return &buf[pos..];
        }
    }
}

pub(super) fn graph_length_writable(graph: Json, level: Integrity) -> bool {
    if level == Integrity::Frozen {
        return false;
    }
    if !graph.is_null()
        && let Some(member) = own(graph, Name::from_bytes(b"length"))
    {
        return unsafe { object::attributes(graph, member) } & READ_ONLY == 0;
    }
    true
}

pub(super) fn array_length_writable(value: Json) -> bool {
    graph_length_writable(existing_storage(value), crate::weak::integrity(value))
}

pub(super) fn freeze_array_length(value: Json) {
    let object = storage(value);
    if !object.is_null() {
        put_member(
            object,
            keys::LENGTH.node(),
            null_mut(),
            NATIVE_FIELD | READ_ONLY | PERMANENT,
        );
    }
}

fn array_member(graph: Json, index: u32) -> Option<Member> {
    // SAFETY: optional finished property object with its indices in ascending order.
    let (i, member) = unsafe { object::last_index(graph, index + 1)? };
    (i == index).then_some(member)
}

pub(super) fn delete_array_element(array: ArrayValue, index: u32) -> bool {
    let level = crate::weak::integrity(array.value());
    let graph = existing_storage(array.value());
    if let Some(member) = array_member(graph, index) {
        let flags = unsafe { object::attributes(graph, member) };
        if level >= Integrity::Sealed || flags & PERMANENT != 0 {
            return false;
        }
        unsafe { object::remove(graph, member) };
        return true;
    }

    if index < array.length() && array.dense_present(index) {
        if level >= Integrity::Sealed {
            return false;
        }
        array.hole(index);
    }
    true
}

/// Convert `value` to an array length (ToUint32 == ToNumber), raising TypeError for BigInt/Symbol
/// and RangeError for non-uint32 numbers (including plain objects whose ToNumber is NaN).
pub(super) fn to_array_length(value: Json) -> Option<u32> {
    view::valid_length(json_to_number(value, true)?)
}

/// Write an array element or, as ArraySetLength does, the length; false after a raise.
fn write_array(array: ArrayValue, key: ArrayKey, value: Json, frozen: Option<Message>) -> bool {
    let level = crate::weak::integrity(array.value());
    match key {
        ArrayKey::Element(index) => {
            let graph = existing_storage(array.value());
            if let Some(member) = array_member(graph, index) {
                let flags = unsafe { object::attributes(graph, member) };
                if level == Integrity::Frozen || flags & READ_ONLY != 0 {
                    if let Some(frozen) = frozen {
                        perry_rt_sys::raise(TYPE_ERROR, messages::text(frozen));
                    }
                    return false;
                }
                let key_node = unsafe { object::key(graph, member) };
                store(graph, Some(member), key_node, value, null_mut(), flags);
                return true;
            }

            let refused = level == Integrity::Frozen
                || (index >= array.length() && !array_length_writable(array.value()))
                || (level != Integrity::Extensible && !array.dense_present(index));
            if refused {
                if let Some(frozen) = frozen {
                    perry_rt_sys::raise(TYPE_ERROR, messages::text(frozen));
                }
                return false;
            }
            if !array.store_dense(index, value) {
                let ArrayValue::Json(raw) = array else {
                    raise_invalid_value();
                    return false;
                };
                array.hole(index);
                store(
                    storage(raw),
                    None,
                    index_text(index),
                    value,
                    null_mut(),
                    ENUMERABLE,
                );
            }
        }
        ArrayKey::Length => {
            let Some(length) = to_array_length(value) else {
                return false;
            };
            let patch = attributes::Patch {
                enumerable: None,
                configurable: None,
                kind: attributes::KindPatch::Data {
                    writable: None,
                    value: Some(length),
                },
            };
            if !attributes::array_set_length(&mut define::ArrayTarget(array), patch) {
                if frozen.is_some() {
                    let msg = if array_length_writable(array.value()) {
                        Message::DeleteProperty
                    } else {
                        Message::AssignReadOnly
                    };
                    perry_rt_sys::raise(TYPE_ERROR, messages::text(msg));
                }
                return false;
            }
        }
    }
    true
}

/// The property `name` of `value` or of its nearest prototype that has one.
/// A present property can hold the null pointer used to represent undefined.
pub(super) fn lookup(value: Json, name: Name) -> Option<Entry> {
    Store.lookup_holder(value, name, true).entry()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_own_data(value: Json, key: Json) -> Json {
    Store.own_data(value, key)
}

pub(super) fn own_entry(value: Json, name: Name) -> Option<Entry> {
    Store.lookup_holder(value, name, false).entry()
}

/// A reconfigured element replaces its dense slot. An accessor shadows the prototype
/// even on native data reads, which cannot call the getter.
pub(super) fn stored_element(array: Json, index: u32) -> Option<Json> {
    let graph = existing_storage(array);
    if graph.is_null() {
        return None;
    }
    let mut buf = [0; 10];
    let entry = Store.stored_entry(graph, Name::from_bytes(index_bytes(index, &mut buf)))?;
    Some(Store.data_value(entry).unwrap_or(null_mut()))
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
pub(crate) extern "C" fn std_json_is_element_key(object: Json, key: Json) -> bool {
    Store.indexed(object, key_from(key))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_property_write(
    object: Json,
    key: Json,
    value: Json,
    resolve: bool,
) -> Json {
    write_property(object, key, value, resolve).unwrap_or(value)
}

/// Returns the assigned value or the setter slot, and None after a raise.
pub(super) fn write_property(object: Json, key: Json, value: Json, resolve: bool) -> Option<Json> {
    let key = unsafe { std_json_property_key(key) };
    let name = unsafe { Name::of(key) };
    if !settable(object, name) {
        return None;
    }
    let found = match Store.lookup_holder(object, name, true) {
        Lookup::Found(holder, entry) => Some((holder, entry)),
        // An invalid index stops Set at a typed array prototype without creating a property.
        Lookup::InvalidIndex(holder) if holder != object => return Some(value),
        _ => None,
    };
    let private =
        found.is_some_and(|(holder, entry)| holder == object && entry.attributes & PRIVATE != 0);
    if let Some((_, entry)) = found
        && entry.is_error_stack()
    {
        entry.set_error_stack(value);
        return Some(value);
    }
    if let Some((holder, entry)) = found
        && let attributes = match holder == object {
            // Every own property of a frozen object is read-only, which a private name is not.
            true if property_integrity(object, name) == Integrity::Frozen && !private => {
                entry.attributes | READ_ONLY
            }
            true => entry.attributes,
            // An inherited override member's setter defines an own property on `object`.
            false if is_override(holder, own_attributes(holder, name, entry)) => 0,
            // Otherwise the property is as a descriptor shows it: fixed on a frozen holder.
            false => reported_attributes(holder, name, entry),
        }
        && attributes & (READ_ONLY | ACCESSOR) != 0
    {
        if resolve && !entry.is_data() && !Store.accessor(entry.slot, true).is_null() {
            return Some(entry.slot);
        }
        // Node's setter of a built-in member names the key in a template, which throws when it
        // converts a symbol.
        if holder == object
            && tag(key) == SYMBOL
            && is_override(holder, own_attributes(holder, name, entry))
        {
            symbols::symbol_text(key);
            return None;
        }
        let message = if entry.is_data() {
            Message::AssignReadOnly
        } else {
            Message::SetGetterOnly
        };
        perry_rt_sys::raise(TYPE_ERROR, messages::text(message));
        return None;
    }
    if let Some(array) = ArrayValue::of(object)
        && let Some(name) = name.bytes()
        && let Some(element) = array_key(name)
    {
        return write_array(array, element, value, Some(Message::AddProperty)).then_some(value);
    } else if let Some(elements) = view::typed_elements(object)
        && let element @ (ElementKey::Index(_) | ElementKey::Invalid) = element_key(name)
    {
        let index = match element {
            ElementKey::Index(index) => index,
            _ => u32::MAX,
        };
        view::store_element(elements, index, value)?;
    } else {
        let (target, prior) = target(object, name, Some(Message::AddProperty), private)?;
        let place = (target, key, prior);
        let attributes = prior.map_or(ENUMERABLE, |member| unsafe {
            object::attributes(target, member) & !NATIVE_FIELD
        });
        return store_own(object, place, value, null_mut(), attributes).then_some(value);
    }
    Some(value)
}

/// An object key can run user code. A nullish base fails before that conversion.
/// Primitive keys retain the key-specific errors in checked and settable.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_check_key_base(value: Json, key: Json, write: bool) {
    Store.check_key_base(value, key, write);
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_property_read(value: Json, key: Json, resolve: bool) -> Json {
    Store.property_read(value, key, resolve)
}

#[inline(always)]
pub(super) fn read(value: Json, name: Name, mode: Read) -> Json {
    Store.read(value, name, mode)
}

/// A property that Error.prototype.toString reads.
#[derive(Clone, Copy)]
pub(crate) enum ErrorField {
    Name,
    Message,
}

impl ErrorField {
    fn key(self) -> &'static [u8] {
        match self {
            Self::Name => b"name",
            Self::Message => b"message",
        }
    }

    /// The text Error.prototype.toString uses when the property is undefined.
    pub(crate) fn default_text(self) -> &'static str {
        match self {
            Self::Name => "Error",
            Self::Message => "",
        }
    }
}

/// The property `field` of `value`, own or inherited, as Error.prototype.toString reads it:
/// undefined when absent. Unlike [read] it neither formats a stack nor converts a key, so
/// formatting an error recurses into no other formatting. `None` after a raise.
pub(crate) fn error_field(value: Json, field: ErrorField) -> Option<Json> {
    if tag(value) == EXCEPTION && prototypes::explicit_prototype(value).is_none() {
        return builtin_chain_field(value, field);
    }
    for holder in ancestors(value) {
        if let Some(found) = own_error_field(holder, field)? {
            return Some(found);
        }
    }
    Some(null_mut())
}

/// [error_field] of the error view `view` whose prototype is its kind's built-in one: the view's
/// own property, otherwise what the frozen built-in prototypes give, the kind's name and an
/// empty message, or for a `DOMException` what its getters read from the error.
fn builtin_chain_field(view: Json, field: ErrorField) -> Option<Json> {
    if let Some(found) = own_error_field(view, field)? {
        return Some(found);
    }
    // SAFETY: an error view holds its error at 8.
    let error = unsafe { pointer(view, 8) };
    Some(
        match (super::dom_exception_property(error, field.key()), field) {
            (Some(value), _) => value,
            (None, ErrorField::Name) => crate::exception::kind_name(error),
            (None, ErrorField::Message) => super::string_node(b""),
        },
    )
}

/// The own property `field` of `holder` as [error_field] reads it, `Some(None)` when absent. A
/// getter, a typed field and a function's own name raise, since the runtime would have to
/// compute them. `None` after a raise.
fn own_error_field(holder: Json, field: ErrorField) -> Option<Option<Json>> {
    let storage = existing_storage(holder);
    let entry = Store.stored_entry(storage, Name::from_bytes(field.key()));
    let computed = match entry {
        Some(entry) => !entry.is_data() || entry.attributes & NATIVE_FIELD != 0,
        None => tag(holder) == FUNCTION && matches!(field, ErrorField::Name),
    };
    if computed {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::ErrorGetter));
        return None;
    }
    Some(entry.map(Entry::value))
}

/// The getter (or with `write`, the setter) of an accessor pair a resolved access returned.
#[unsafe(export_name = "std_json_accessor")]
pub(crate) extern "C" fn accessor(pair: Json, write: bool) -> Json {
    Store.accessor(pair, write)
}

/// A private name is an own symbol. Diagnostics show its lexical spelling.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_has_private(
    value: Json,
    key: Json,
    text: Json,
    access: perry_rt_sys::json::PrivateAccess,
) -> bool {
    use perry_rt_sys::json::PrivateAccess::*;
    if is_object(value) {
        return own_entry(value, unsafe { Name::of(key) }).is_some();
    }
    let name = unsafe { Name::of(text) };
    match access {
        BrandCheck => raise_in(name, value),
        Read => {
            checked(value, Access::Read(name));
        }
        Write => {
            settable(value, name);
        }
    }
    false
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_has_property(
    value: Json,
    key: Json,
    inherited: bool,
) -> bool {
    let name = key_from(key);
    if inherited && !is_object(value) {
        raise_in(name, value);
        return false;
    }
    if !checked(value, Access::Object) {
        return false;
    }
    if inherited {
        lookup(value, name)
    } else {
        own_entry(value, name)
    }
    .is_some()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_extensible(value: Json) -> bool {
    is_object(value) && crate::weak::integrity(value) == Integrity::Extensible
}

/// `Object.isSealed`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_sealed(value: Json) -> bool {
    test_integrity(value, false)
}

/// `Object.isFrozen`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_frozen(value: Json) -> bool {
    test_integrity(value, true)
}

/// Whether `value` is sealed, or with `frozen` frozen, as V8 tests it: it is no object, or one
/// that admits no new property and whose own properties are all permanent, and with `frozen`
/// accessors or read-only. As in V8, an array's `length` does not count, and a byte view's
/// elements are permanent but writable.
fn test_integrity(value: Json, frozen: bool) -> bool {
    if !is_object(value) {
        return true;
    }
    let level = crate::weak::integrity(value);
    if level == Integrity::Extensible {
        return false;
    }
    let elements = view::typed_array_length(value);
    if frozen && elements.is_some_and(|length| length > 0) {
        return false;
    }
    if level == Integrity::Frozen || level == Integrity::Sealed && !frozen {
        return true;
    }
    let array = view::array_length(value).is_some();
    own_keys(value, Keys::All).values().all(|key| {
        // SAFETY: an own key is a live `STRING` or `SYMBOL` node.
        let name = unsafe { Name::of(key) };
        if array && matches!(name.bytes(), Some(b"length"))
            || elements.is_some() && !matches!(element_key(name), ElementKey::Property)
        {
            return true;
        }
        own_entry(value, name).is_none_or(|entry| {
            let attributes = reported_attributes(value, name, entry);
            attributes & PERMANENT != 0 && (!frozen || attributes & (ACCESSOR | READ_ONLY) != 0)
        })
    })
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
    if !checked(value, Access::Object) {
        return null_mut();
    }
    let Some(entry) = own_entry(value, name) else {
        return null_mut();
    };
    let attrs = reported_attributes(value, name, entry);
    let result = new_node(OBJECT);
    let write = |key: &'static perry_rt_sys::json::StaticKey, v| {
        put_member(result, key.node(), v, ENUMERABLE)
    };
    let boolean = |test| scalar_node(BOOLEAN, u32::from(test));
    // FromPropertyDescriptor's order.
    if attrs & ACCESSOR != 0 {
        let Some((getter, setter)) = entry.accessors() else {
            perry_rt_sys::raise_static!(TYPE_ERROR, "A built-in override has no getter");
            return null_mut();
        };
        write(&keys::GET, getter);
        write(&keys::SET, setter);
    } else {
        write(&keys::VALUE, entry.value());
        write(&keys::WRITABLE, boolean(attrs & READ_ONLY == 0));
    }
    write(&keys::ENUMERABLE, boolean(attrs & ENUMERABLE != 0));
    write(&keys::CONFIGURABLE, boolean(attrs & PERMANENT == 0));
    result
}

/// The attributes of `entry`, the own property `name` of `value`: those it stores, except that
/// the `length` of an array or a string is neither enumerable nor configurable.
fn own_attributes(value: Json, name: Name, entry: Entry) -> u32 {
    if matches!(name.bytes(), Some(b"length"))
        && (view::array_length(value).is_some() || unsafe { word(value, 0) } == STRING)
    {
        (entry.attributes & !ENUMERABLE) | PERMANENT
    } else {
        entry.attributes
    }
}

/// [own_attributes] as a descriptor shows them: an override member is an accessor, every
/// property of a frozen object or a string is fixed, and every property of a sealed object is
/// permanent.
fn reported_attributes(value: Json, name: Name, entry: Entry) -> u32 {
    let mut attributes = own_attributes(value, name, entry);
    if is_override(value, attributes) {
        attributes |= ACCESSOR;
    }
    match property_integrity(value, name) {
        _ if unsafe { word(value, 0) } == STRING => attributes |= READ_ONLY | PERMANENT,
        Integrity::Frozen => attributes |= READ_ONLY | PERMANENT,
        Integrity::Sealed => attributes |= PERMANENT,
        _ => {}
    }
    attributes
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_enumerable_property(object: Json, key: Json) -> bool {
    let name = key_from(key);
    checked(object, Access::Object)
        && own_entry(object, name)
            .is_some_and(|entry| reported_attributes(object, name, entry) & ENUMERABLE != 0)
}

/// The `delete` operator. Modules are strict code, where deleting a non-configurable property
/// throws.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_delete(value: Json, key: Json) -> bool {
    delete(value, key, true)
}

/// `Reflect.deleteProperty` of an object: false where the `delete` operator throws.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_reflect_delete(value: Json, key: Json) -> bool {
    delete(value, key, false)
}

/// [[Delete]] of `key` from `value`: whether it has no such property now, after raising the
/// strict-mode TypeError instead of returning false when `throw` holds.
fn delete(value: Json, key: Json, throw: bool) -> bool {
    if !checked(value, Access::Object) {
        return false;
    }
    let key = key_from(key);
    let undeletable = || {
        if throw {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DeleteProperty));
        }
        false
    };
    if crate::weak::integrity(value) >= Integrity::Sealed {
        return own_entry(value, key).is_none() || undeletable();
    }
    if let Some(length) = view::typed_array_length(value)
        && let ElementKey::Index(index) = element_key(key)
        && index < length
    {
        return undeletable();
    }
    if let Some(array) = ArrayValue::of(value)
        && let Some(name) = key.bytes()
    {
        if name == b"length" {
            return undeletable();
        }
        if let Some(index) = array_index(name) {
            return if delete_array_element(array, index) {
                true
            } else {
                undeletable()
            };
        }
    }
    let object = storage(value);
    if let Some(member) = own(object, key) {
        let flags = unsafe { object::attributes(object, member) };
        if flags & PERMANENT != 0 {
            return undeletable();
        }
        if flags & NATIVE_FIELD != 0
            && let Some(index) = view::declared_field(value, key)
            && !view::store_field(value, index, object::hole())
        {
            return undeletable();
        }
        unsafe { object::remove(object, member) };
    }
    true
}
