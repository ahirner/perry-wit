mod define;
mod prototypes;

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
    ancestors, error_kind, has_null_prototype, inherited_element, object_to_string,
};
use prototypes::{builtin_prototype, prototype, prototype_value};
use view::ArrayValue;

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

    /// The getter and setter of an accessor, or of an override member ([is_override]) once
    /// [install_overrides] gave it a pair, which its slot holds after its value.
    fn accessors(self) -> Option<(Json, Json)> {
        if self.is_error_stack() {
            return super::stack_accessors();
        }
        if self.attributes & ACCESSOR != 0 {
            return Some((self.value(), member_value(self.setter())));
        }
        let pair = self.setter();
        (tag(pair) == MEMBER).then(|| (member_value(pair), member_value(setter(pair))))
    }
}

/// The attributes of an error's own `stack` member: an accessor whose functions all errors share
/// ([crate::exception::stack_accessors]), whose pair holds the stack once a read formatted it.
pub(super) const ERROR_STACK: u32 = ACCESSOR | NATIVE_FIELD;

impl Entry {
    fn is_error_stack(self) -> bool {
        self.attributes & ERROR_STACK == ERROR_STACK
    }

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

/// A generator object for a call of the generator function whose own properties are
/// `properties`. A non-object `prototype` falls back to the intrinsic named by `name`.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_generator(
    table: &mut crate::weak::Collection,
    resume: Json,
    properties: Json,
    name: *mut u8,
) -> Json {
    let prototype = object_member(properties, b"prototype");
    let prototype = if is_object(prototype) {
        prototype
    } else {
        builtin_prototype(unsafe { crate::runtime::bytes(name) })
    };
    let object = new_object(prototype);
    crate::weak::std_weak_set(table, object, resume);
    object
}

/// The own properties of a generator function, which its function object and its calls share:
/// those of the function object at `index` ([reflection::own_function_properties]), and a
/// `prototype` that inherits from the intrinsic named by `name`.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_generator_properties(index: u32, name: *mut u8) -> Json {
    let object = reflection::own_function_properties(index);
    let prototype = new_object(builtin_prototype(unsafe { crate::runtime::bytes(name) }));
    put_member(object, keys::PROTOTYPE.node(), prototype, PERMANENT);
    object
}

use object::new_object;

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
    let merge = entry.is_some_and(|entry| flags & entry.attributes & ACCESSOR != 0);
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
    let Some(name) = key.bytes() else {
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

/// Write an array element or, as ArraySetLength does, the length; false after a raise. A
/// frozen `array`, or one that admits no new element where it adds one, raises `frozen` if
/// there is one, which says whether a write or a definition adds the element; a sealed one
/// deletes none of its elements, so a shorter length stops above the last one and raises.
fn write_array(array: ArrayValue, key: ArrayKey, value: Json, frozen: Option<Message>) -> bool {
    let level = crate::weak::integrity(array.value());
    let refused = match key {
        ArrayKey::Element(index) => {
            level == Integrity::Frozen
                || level != Integrity::Extensible
                    && view::own_element(array.value(), index).is_none()
        }
        ArrayKey::Length => level == Integrity::Frozen,
    };
    if refused {
        if let Some(frozen) = frozen {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(frozen));
        }
        return false;
    }
    match (key, array) {
        (ArrayKey::Element(index), ArrayValue::Json(array)) => unsafe {
            object::set_element(array, index, element_value(value))
        },
        (ArrayKey::Element(index), compiled) => {
            if !compiled.store_compiled(index, value) {
                raise_invalid_value();
                return false;
            }
        }
        (ArrayKey::Length, _) => {
            let Some(length) = to_number(value).and_then(view::valid_length) else {
                return false;
            };
            let present = |index| view::own_element(array.value(), index).is_some();
            let kept = view::kept_length(level, array.length(), length, present);
            array.set_length(kept);
            if kept != length {
                if frozen.is_some() {
                    perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DeleteProperty));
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
    lookup_holder(value, name).map(|(_, entry)| entry)
}

/// [lookup], with the object that holds the property.
fn lookup_holder(mut value: Json, name: Name) -> Option<(Json, Entry)> {
    if !checked(value, Access::Read(name)) {
        return None;
    }
    while !matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        if let Some(entry) = own_entry(value, name) {
            return Some((value, entry));
        }
        // A byte view's numeric keys name only its elements, so no prototype holds them.
        if let Some(length) = view::typed_array_length(value)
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
    if !checked(value, Access::Read(name)) {
        return None;
    }
    let native = tag(value) == VIEW;
    let function_field =
        tag(value) == FUNCTION && matches!(name.bytes(), Some(b"length" | b"name" | b"prototype"));
    let storage = if function_field {
        reflection::function_properties(value, null_mut())
    } else {
        existing_storage(value)
    };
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
    if let Some(bytes) = name.bytes()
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
    let name = unsafe { Name::of(key) };
    if !settable(object, name) {
        return value;
    }
    let found = lookup_holder(object, name);
    let private =
        found.is_some_and(|(holder, entry)| holder == object && entry.attributes & PRIVATE != 0);
    if let Some((_, entry)) = found
        && entry.is_error_stack()
    {
        entry.set_error_stack(value);
        return value;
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
        if resolve && entry.attributes & ACCESSOR != 0 && !member_value(entry.setter()).is_null() {
            return entry.slot;
        }
        // Node's setter of a built-in member names the key in a template, which throws when it
        // converts a symbol.
        if holder == object
            && tag(key) == SYMBOL
            && is_override(holder, own_attributes(holder, name, entry))
        {
            symbols::symbol_text(key);
            return value;
        }
        let message = match entry.attributes & ACCESSOR {
            0 => Message::AssignReadOnly,
            _ => Message::SetGetterOnly,
        };
        perry_rt_sys::raise(TYPE_ERROR, messages::text(message));
        return value;
    }
    if let Some(array) = ArrayValue::of(object)
        && let Some(name) = name.bytes()
        && let Some(element) = array_key(name)
    {
        write_array(array, element, value, Some(Message::AddProperty));
    } else if let Some(elements) = view::typed_elements(object)
        && let element @ (ElementKey::Element(_) | ElementKey::Invalid) =
            element_key(name, elements.length())
    {
        // The value converts before the key is checked, so a BigInt throws at any key.
        if let Some(number) = to_number(value)
            && let ElementKey::Element(index) = element
        {
            elements.set(index, number);
        }
    } else if let Some((target, prior)) = target(object, name, Some(Message::AddProperty), private)
    {
        let place = (target, key, prior);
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

pub(super) fn read_own(value: Json, name: Name) -> Json {
    if matches!(name.bytes(), Some(b"description")) && tag(value) == SYMBOL {
        let text = symbols::std_symbol_description(value);
        return NonNull::new(text).map_or(null_mut(), |s| s.as_ptr());
    }
    match own_entry(value, name) {
        Some(entry) if entry.is_error_stack() => entry.error_stack(value),
        Some(entry) if entry.attributes & ACCESSOR == 0 => entry.value(),
        _ => null_mut(),
    }
}

pub(super) fn read(value: Json, name: Name, resolve: bool) -> Json {
    if matches!(name.bytes(), Some(b"description")) && tag(value) == SYMBOL {
        let text = symbols::std_symbol_description(value);
        return NonNull::new(text).map_or(null_mut(), |s| s.as_ptr());
    }
    match lookup_holder(value, name) {
        Some((holder, entry)) if entry.is_error_stack() => entry.error_stack(holder),
        Some((_, entry)) if entry.attributes & ACCESSOR == 0 => entry.value(),
        Some((_, entry)) if resolve => {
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
    if tag(value) == EXCEPTION && !prototypes::replaced(value) {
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
    let entry = own(storage, Name::from_bytes(field.key()))
        .map(|member| Entry::member(storage, member))
        .filter(|entry| tag(entry.slot) != ABSENT);
    let computed = match entry {
        Some(entry) => entry.attributes & (ACCESSOR | NATIVE_FIELD) != 0,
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
    if tag(pair) != MEMBER {
        return null_mut();
    }
    member_value(if write { setter(pair) } else { data(pair) })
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
            || elements
                .is_some_and(|length| !matches!(element_key(name, length), ElementKey::Property))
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
        && let ElementKey::Element(_) = element_key(key, length)
    {
        return undeletable();
    }
    if let Some(len) = view::array_length(value)
        && let Some(name) = key.bytes()
    {
        if name == b"length" {
            return undeletable();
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
