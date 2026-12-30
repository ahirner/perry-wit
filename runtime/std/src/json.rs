//! JSON values (`JSON.parse`) and the writer behind typed `JSON.stringify`.
//!
//! Objects keep their members in an archetype layout plus their own slots, and arrays their
//! elements, in property order (see `perry_rt_sys::json::object`).
mod properties;
use core::ptr::null_mut;
use perry_rt_sys::json::{keys, member, object};
use perry_rt_sys::messages::{self, Message};
pub(crate) use properties::Json;
use properties::{Entry, Name, Read, data, member_value};
mod order;
pub(crate) mod reflection;
mod symbols;
mod view;
mod writer;

use perry_rt_sys::{number::Number, static_text};
pub(crate) use properties::{ErrorField, error_field};
pub(crate) use reflection::std_json_display;
pub(crate) use symbols::unregistered_symbol;
pub(crate) use view::typed_array_length;

use crate::runtime::{TYPE_ERROR, from_static, raise, scalars_length};

use perry_rt_sys::json::{
    MEMBER_COUNT, METADATA, NODE_FLAGS, ObjectSlot, ValueClass, address, array_index, function,
    kind::*, new_node, node, pointer, set_word, word,
};
use perry_rt_sys::layout::{descriptor, exception::DOM_EXCEPTIONS};

/// The property `key` of `value` as [[Get]] reads it, without calling a getter, which the
/// runtime cannot: `None` after raising for one.
pub(crate) fn read_data(value: Json, key: &[u8]) -> Option<Json> {
    let read = properties::read(value, Name::from_bytes(key), Read::Resolve);
    if tag(read) == MEMBER {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::ErrorGetter));
        return None;
    }
    Some(read)
}

/// Whether `value` has the property `key`, as the `in` operator tests it.
pub(crate) fn has_property(value: Json, key: &[u8]) -> bool {
    properties::lookup(value, Name::from_bytes(key)).is_some()
}

/// The getter and setter of `stack` that all errors share, as an array a module cell retains.
static STACK_ACCESSORS: core::sync::atomic::AtomicPtr<u8> =
    core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());

/// Installs the shared getter and setter of `stack`, which a program that can show the
/// descriptor of an error's `stack` makes.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_install_stack_accessors(pair: Json) {
    STACK_ACCESSORS.store(pair, core::sync::atomic::Ordering::Relaxed);
}

/// The shared getter and setter of `stack`, once installed.
fn stack_accessors() -> Option<(Json, Json)> {
    let pair = STACK_ACCESSORS.load(core::sync::atomic::Ordering::Relaxed);
    if pair.is_null() {
        return None;
    }
    Some((view::own_element(pair, 0)?, view::own_element(pair, 1)?))
}

pub(crate) fn tag(value: *mut u8) -> u32 {
    if value.is_null() {
        UNDEFINED
    } else {
        unsafe { word(value, 0) }
    }
}

fn with_slot(prototype: Json, slot: ObjectSlot, value: Json) -> Json {
    let owner = match slot {
        ObjectSlot::Generator => object::new_with_capacity(prototype, 0),
        _ => object::new_object(prototype),
    };
    unsafe {
        set_word(owner, NODE_FLAGS, slot as u32);
        set_word(owner, METADATA, address(value));
    }
    owner
}

fn private_slot(owner: Json, slot: ObjectSlot) -> Json {
    if tag(owner) == OBJECT && slot.matches(unsafe { word(owner, NODE_FLAGS) }) {
        unsafe { pointer(owner, METADATA) }
    } else {
        null_mut()
    }
}

pub(crate) fn identity(value: Json) -> Json {
    match tag(value) {
        VIEW | EXCEPTION | SYMBOL => unsafe { pointer(value, 8) },
        _ => value,
    }
}

pub(crate) fn is_object(value: *mut u8) -> bool {
    properties::read::is_object(tag(value))
}

/// Graph nodes carry the same three numeric representations as generated code.
fn json_number(value: *mut u8) -> Option<Number> {
    let tag = match tag(value) {
        NUMBER => perry_rt_sys::layout::numeric::Tag::Float,
        INT64 => perry_rt_sys::layout::numeric::Tag::Signed,
        UINT64 => perry_rt_sys::layout::numeric::Tag::Unsigned,
        _ => return None,
    };
    // Numeric node tags guarantee an initialized 64-bit payload at offset 8.
    Some(Number::from_numeric(tag, unsafe {
        value.add(8).cast::<u64>().read()
    }))
}

fn numeric_node(number: Number) -> *mut u8 {
    if let Number::Float(value) = number
        && let Some(node) = object::small_integer(value)
    {
        return node;
    }
    let kind = match number {
        Number::Float(_) => NUMBER,
        Number::Signed(_) => INT64,
        Number::Unsigned(_) => UINT64,
    };
    let node = new_node(kind);
    unsafe {
        node.add(8).cast::<u64>().write(number.into_numeric().1);
    }
    node
}

fn json_integer<T: TryFrom<i64> + TryFrom<u64> + Default>(value: Json) -> T {
    json_number(value)
        .and_then(|value| match value {
            Number::Signed(value) => T::try_from(value).ok(),
            Number::Unsigned(value) => T::try_from(value).ok(),
            Number::Float(value)
                if value.abs() <= (1u64 << 53) as f64 && (value as i64) as f64 == value =>
            {
                T::try_from(value as i64).ok()
            }
            Number::Float(_) => None,
        })
        .unwrap_or_else(|| {
            raise(TYPE_ERROR, static_text!(descriptor::SCHEMA_MISMATCH));
            T::default()
        })
}

/// A string node retaining its immutable UTF-8 payload through the exact pointer map.
fn string_node(bytes: &[u8]) -> *mut u8 {
    // SAFETY: the header's owner retains the immutable payload.
    unsafe {
        perry_rt_sys::adopt_counted(
            bytes.as_ptr().cast_mut(),
            bytes.len() as u32,
            scalars_length(bytes),
        )
    }
}

fn string_bytes(node: *mut u8) -> &'static [u8] {
    // SAFETY: callers pass string nodes, which are string headers.
    unsafe { crate::runtime::bytes(node) }
}

/// What an operation on `undefined` or `null` does, which words the TypeError it throws.
#[derive(Clone, Copy)]
enum Access<'k> {
    /// A read of the property, as `value.key` does.
    Read(properties::Name<'k>),
    /// A conversion to an object, as `Object.keys`, `Object.hasOwn` and `delete` do.
    Object,
}

/// Whether `value` is neither `undefined` nor `null`; otherwise raises Node's TypeError for
/// `access`. Inlined, so a caller with a fixed `access` links only that access's message.
#[inline(always)]
fn checked(value: *mut u8, access: Access) -> bool {
    let Some(nullish) = nullish(value) else {
        return true;
    };
    match access {
        Access::Read(name) => raise_read(value, nullish, name),
        Access::Object => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot convert undefined or null to object");
        }
    }
    false
}

/// Raises Node's TypeError for reading `name` of `value`, the nullish value `nullish` names.
#[inline(never)]
fn raise_read(value: *mut u8, nullish: &[u8], name: properties::Name) {
    if symbols::is_iterator_symbol(name.node()) {
        raise_not_iterable(value);
    } else {
        raise_nullish(
            [b"Cannot read properties of ", nullish, b" (reading '"],
            name,
        );
    }
}

/// The text of a `null` or `undefined` value; none for another value.
fn nullish(value: *mut u8) -> Option<&'static [u8]> {
    properties::read::nullish(tag(value)).map(str::as_bytes)
}

/// Raises V8's TypeError for a read of the iterator method of `undefined` or `null`.
fn raise_not_iterable(value: *mut u8) {
    let shown: &[u8] = if tag(value) == NULL {
        b"object null"
    } else {
        b"undefined"
    };
    let suffix = b" is not iterable (cannot read property Symbol(Symbol.iterator))";
    let text = crate::runtime::Buffer::join([shown, suffix], b"");
    // SAFETY: UTF-8 parts.
    perry_rt_sys::raise_string(TYPE_ERROR, unsafe { text.into_string() });
}

/// Whether `value` is neither `undefined` nor `null`; otherwise raises Node's TypeError for a
/// write of `name`.
fn settable(value: Json, name: properties::Name) -> bool {
    let Some(nullish) = nullish(value) else {
        return true;
    };
    let [prefix, verb] = [Message::SetProperties, Message::Setting].map(messages::text);
    raise_nullish(
        [
            prefix.as_str().as_bytes(),
            nullish,
            verb.as_str().as_bytes(),
        ],
        name,
    );
    false
}

/// The text of the key `name` names in a message: a string, or a symbol's descriptive string.
fn key_text(name: properties::Name) -> crate::runtime::Buffer {
    if let Some(bytes) = name.bytes() {
        crate::runtime::Buffer::join([bytes], b"")
    } else {
        reflection::symbol_descriptive(name.node())
    }
}

/// Raises a TypeError of `parts`, then the key `name` names, then `')`.
fn raise_nullish(parts: [&[u8]; 3], name: properties::Name) {
    let [prefix, value, verb] = parts;
    let key = key_text(name);
    let text = crate::runtime::Buffer::join([prefix, value, verb, key.as_slice(), b"')"], b"");
    // SAFETY: fixed UTF-8 parts and a UTF-8 key.
    perry_rt_sys::raise_string(TYPE_ERROR, unsafe { text.into_string() });
}

/// Raises Node's TypeError for `name in value` of a `value` that is not an object.
fn raise_in(name: properties::Name, value: *mut u8) {
    let key = key_text(name);
    // SAFETY: a displayed value is a live string.
    let shown = unsafe { crate::runtime::bytes(reflection::std_json_display(value)) };
    let parts = [
        &b"Cannot use 'in' operator to search for '"[..],
        key.as_slice(),
        b"' in ",
        shown,
    ];
    let text = crate::runtime::Buffer::join(parts, b"");
    // SAFETY: fixed UTF-8 parts, a UTF-8 key and a string.
    perry_rt_sys::raise_string(TYPE_ERROR, unsafe { text.into_string() });
}

/// The `name` or `message` of `error` if it is a `DOMException`, whose prototype's getters read
/// them from the error's struct.
fn dom_exception_property(error: *mut u8, name: &[u8]) -> Option<*mut u8> {
    // SAFETY: a live exception object, whose first word is its kind.
    if !perry_rt_sys::layout::exception::is(DOM_EXCEPTIONS, unsafe { word(error, 0) }) {
        return None;
    }
    match name {
        b"name" => Some(crate::exception::kind_name(error)),
        b"message" => Some(crate::runtime::exception_message(error)),
        _ => None,
    }
}

fn builtin_property(value: *mut u8, name: &[u8]) -> Option<*mut u8> {
    unsafe {
        Some(match word(value, 0) {
            VIEW => return view::property(value, name),
            EXCEPTION => return dom_exception_property(pointer(value, 8), name),
            OBJECT if name == b"length" => {
                std_json_from_number(f64::from(view::array_length(value)?))
            }
            ARRAY if name == b"length" => std_json_from_number(f64::from(object::length(value))),
            ARRAY => array_slot(value, array_index(name)?)?,
            STRING if name == b"length" => {
                std_json_from_number(f64::from(scalars_length(string_bytes(value))))
            }
            STRING => string_elements(value).nth(array_index(name)? as usize)?,
            _ => return None,
        })
    }
}

fn string_elements(value: Json) -> impl Iterator<Item = Json> {
    string_bytes(value)
        .chunk_by(|_, &b| perry_rt_sys::utf8::is_continuation(b))
        .map(|scalar| unsafe {
            // An interior pointer retains the immutable payload.
            perry_rt_sys::adopt_counted(scalar.as_ptr().cast_mut(), scalar.len() as u32, 1)
        })
}

/// The members of a property object with their entries, in property order; none for null.
fn members(object: Json) -> impl Iterator<Item = (object::Member, Entry)> {
    core::ptr::NonNull::new(object)
        .into_iter()
        // SAFETY: a non-null property object is a live `OBJECT` node.
        .flat_map(|object| unsafe { object::members(object.as_ptr()) })
        .map(move |member| (member, Entry::member(object, member)))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_has_accessors(value: Json) -> bool {
    matches!(tag(value), OBJECT | ARRAY | VIEW)
        && members(properties::existing_storage(value)).any(|(_, entry)| !entry.is_data())
}

/// The own member named `name` of a property object.
fn member_entry(object: *mut u8, name: &[u8]) -> Option<Entry> {
    properties::own(object, Name::from_bytes(name)).map(|member| Entry::member(object, member))
}

fn object_member(object: *mut u8, name: &[u8]) -> *mut u8 {
    member_entry(object, name).map_or(core::ptr::null_mut(), Entry::value)
}

/// A member read for typed decoding: a present `undefined` member stays an `UNDEFINED` node,
/// so the decoder can tell it from an omitted one.
///
/// # Safety
/// `name` must be a string.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_field(value: *mut u8, name: *mut u8) -> *mut u8 {
    let name = unsafe { crate::runtime::bytes(name) };
    let entry = if tag(value) == OBJECT {
        member_entry(value, name)
    } else {
        properties::own_entry(value, Name::from_bytes(name))
    };
    entry.map_or(core::ptr::null_mut(), |entry| {
        properties::materialized(entry.data())
    })
}

/// `value[index]` of an array, or `undefined`.
#[inline(always)]
pub(super) fn json_index(value: *mut u8, index: f64, inherited: bool) -> *mut u8 {
    if tag(value) == ARRAY
        && let Some(index) = perry_rt_sys::json::numeric_index(index)
    {
        return if inherited {
            view::element(value, index)
        } else {
            own_array_element(value, index).unwrap_or(core::ptr::null_mut())
        };
    }
    let mut text = [0; 40];
    let name = Name::from_bytes(crate::runtime::number_format(index, &mut text));
    properties::read(value, name, Read::data(inherited))
}

/// `value[index]` of an array, or `undefined` (walks prototype chain on holes).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_index(value: *mut u8, index: f64) -> *mut u8 {
    json_index(value, index, true)
}

/// `value[index]` of an array, or `undefined` (own elements only; links no prototype code).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_index_own(value: *mut u8, index: f64) -> *mut u8 {
    json_index(value, index, false)
}

fn array_slot(value: Json, index: u32) -> Option<Json> {
    // SAFETY: all callers have established the ARRAY tag.
    let element = unsafe { object::element(value, index) };
    (tag(data(element)) != ABSENT).then_some(element)
}

fn own_array_element(value: Json, index: u32) -> Option<Json> {
    array_slot(value, index)
        .map(member_value)
        .or_else(|| properties::stored_element(value, index))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Keys {
    Enumerable,
    EnumerableProperties,
    Names,
    Symbols,
    All,
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_copy_keys(value: *mut u8) -> *mut u8 {
    if value.is_null() || std_json_is_null(value) != 0 {
        crate::runtime::ReferenceArray::with_capacity(0).finish()
    } else {
        own_keys(value, Keys::All).finish()
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_keys(value: *mut u8) -> *mut u8 {
    own_keys(value, Keys::Enumerable).finish()
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_names(value: *mut u8) -> *mut u8 {
    own_keys(value, Keys::Names).finish()
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_symbols(value: *mut u8) -> *mut u8 {
    own_keys(value, Keys::Symbols).finish()
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_own_keys(value: *mut u8) -> *mut u8 {
    if !is_object(value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Reflect.ownKeys called on non-object");
        return crate::runtime::ReferenceArray::with_capacity(0).finish();
    }
    own_keys(value, Keys::All).finish()
}

/// The keys `for (key in value)` visits: the enumerable string keys of `value` and then of each
/// prototype, without a key that an earlier object has, enumerable or not. None for `undefined`
/// or `null`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_for_in_keys(value: Json) -> Json {
    let mut keys = crate::runtime::ReferenceArray::with_capacity(0);
    let mut seen = crate::runtime::ReferenceArray::with_capacity(0);
    if nullish(value).is_some() {
        return keys.finish();
    }
    // The chain ends at a `null` node.
    for holder in properties::ancestors(value).take_while(|&holder| nullish(holder).is_none()) {
        for key in own_keys(holder, Keys::Names).values() {
            // SAFETY: string keys are live strings.
            let text = |key| unsafe { crate::runtime::bytes(key) };
            if seen.values().any(|prior| text(prior) == text(key)) {
                continue;
            }
            seen.push(key);
            if properties::std_json_enumerable_property(holder, key) {
                keys.push(key);
            }
        }
    }
    keys.finish()
}

/// [std_json_for_in_keys] when only the frozen built-in prototypes, which hold no enumerable
/// property, can be on a prototype chain: the own enumerable string keys.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_for_in_keys_own(value: Json) -> Json {
    match nullish(value) {
        Some(_) => crate::runtime::ReferenceArray::with_capacity(0),
        None => own_keys(value, Keys::Enumerable),
    }
    .finish()
}

fn own_keys(value: *mut u8, keys: Keys) -> crate::runtime::ReferenceArray {
    let enumerable = matches!(keys, Keys::Enumerable | Keys::EnumerableProperties);
    let property_keys = matches!(keys, Keys::All | Keys::EnumerableProperties);
    if !checked(value, Access::Object) {
        return crate::runtime::ReferenceArray::with_capacity(0);
    }
    unsafe {
        let kind = word(value, 0);
        let indexed = if kind == ARRAY {
            Some(object::dense_length(value))
        } else {
            view::indexed_length(value)
        };
        let graph = match kind {
            VIEW => view::key_graph(value),
            FUNCTION => reflection::function_properties(value, core::ptr::null_mut()),
            _ => properties::existing_storage(value),
        };
        let count = if graph.is_null() {
            0
        } else {
            word(graph, MEMBER_COUNT)
        };
        let array = view::ArrayValue::of(value);
        let mut indexed = indexed.filter(|_| keys != Keys::Symbols);
        let mut out = crate::runtime::ReferenceArray::with_capacity(indexed.unwrap_or(count));
        let mut stored = members(graph);
        let mut start = 0;
        loop {
            let item = stored.next();
            if let Some(len) = indexed {
                // Emit each dense run before the next sparse key, then length before the first name.
                let sparse =
                    array.and_then(|_| item.and_then(|(m, _)| object::member_index(graph, m)));
                let end = sparse.map_or(len, |i| i.min(len));
                for i in start..end {
                    if array.is_none_or(|a| a.dense_present(i)) {
                        out.push(index_text(i));
                    }
                }
                start = end;
                if sparse.is_none() {
                    indexed = None;
                    if !enumerable && view::typed_array_length(value).is_none() {
                        out.push(keys::LENGTH.node());
                    }
                }
            }
            let Some((member, entry)) = item else { break };
            let flags = entry.attributes;
            if flags & member::PRIVATE != 0 || (enumerable && flags & member::ENUMERABLE == 0) {
                continue;
            }
            let key = object::key(graph, member);
            if flags & member::SYMBOL_KEY != 0 {
                if keys == Keys::Symbols || property_keys {
                    out.push(key);
                }
            } else if keys != Keys::Symbols
                && tag(entry.data()) != ABSENT
                && !(array.is_some() && crate::runtime::bytes(key) == b"length")
            {
                out.push(key);
            }
        }
        out
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_array_constructor_length(value: *mut u8) -> f64 {
    let Some(length) = json_number(value).map(Number::as_f64) else {
        return -1.0;
    };
    view::valid_length(length).map_or(0.0, f64::from)
}

/// Packed calls store initialized JSON references, including explicit `undefined`.
fn arguments(
    items: &perry_rt_sys::layout::array::Header,
) -> impl ExactSizeIterator<Item = Json> + Clone + '_ {
    let words = if items.len == 0 {
        &[][..]
    } else {
        // SAFETY: the caller passes a nonempty array of `items.len` live references.
        unsafe { core::slice::from_raw_parts(items.data, items.len as usize) }
    };
    words.iter().map(|&item| node(item as u32))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_open_path(
    value: Json,
    path: &perry_rt_sys::layout::array::Header,
) {
    // All owners are fresh WIT inputs here. Their fields cannot have getters or aliases.
    fn open(owner: Json, mut steps: impl Iterator<Item = Json> + Clone) -> Json {
        let owner = view::std_json_snapshot(owner);
        let Some(key) = steps.next() else {
            return owner;
        };
        // SAFETY: the snapshot contains only initialized data fields and dense array elements.
        unsafe {
            match tag(owner) {
                OBJECT if tag(key) == STRING => {
                    if let Some(old) = properties::own_entry(owner, Name::of(key)) {
                        let value = open(old.value(), steps);
                        properties::put_member(owner, key, value, member::ENUMERABLE);
                    }
                }
                ARRAY => {
                    let n = object::length(owner);
                    let indices = if let Some(i) = json_number(key) {
                        let i = i.as_f64() as u32;
                        i..i.saturating_add(1).min(n)
                    } else {
                        0..n
                    };
                    for i in indices {
                        let value = open(object::element(owner, i), steps.clone());
                        object::store_element(owner, i, value);
                    }
                }
                _ => {}
            }
        }
        owner
    }
    open(value, arguments(path));
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_arguments(items: &perry_rt_sys::layout::array::Header) -> Json {
    let result = new_node(OBJECT);
    // SAFETY: a fresh ordinary object.
    unsafe {
        set_word(
            result,
            perry_rt_sys::json::NODE_FLAGS,
            perry_rt_sys::json::ARGUMENTS,
        )
    };
    properties::put_member(
        result,
        keys::LENGTH.node(),
        std_json_from_number(f64::from(items.len)),
        0,
    );
    for (index, item) in (0u32..).zip(arguments(items)) {
        append(result, item, index_text(index));
    }
    result
}

/// `Array(...items)` through a dynamic call or construction: a dynamic array, which can hold own
/// properties and the prototype of a subclass. A single number is the length of an array of
/// holes.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_array_construct(
    items: &perry_rt_sys::layout::array::Header,
) -> Json {
    let array = object::with_capacity(items.len);
    let items = arguments(items);
    if items.len() == 1
        && let Some(length) = items.clone().next().and_then(json_number)
    {
        if let Some(length) = view::valid_length(length.as_f64()) {
            // SAFETY: a fresh `ARRAY` node.
            unsafe { object::set_length(array, length) };
        }
        return array;
    }
    for item in items {
        // SAFETY: a fresh `ARRAY` node and a live reference.
        unsafe { object::push(array, item) };
    }
    array
}

fn expected(value: *mut u8, kind: u32, what: perry_rt_sys::StaticText) -> bool {
    if tag(value) != kind {
        raise(TYPE_ERROR, what);
        return false;
    }
    true
}

perry_rt_sys::wasm_imports!("__perry_helper";
    fn std_string_to_number(string: *mut u8) -> f64 => {
        perry_rt_sys::number::string_to_number(unsafe { crate::runtime::bytes(string) })
    };
);

/// ECMAScript ToNumber of a JSON primitive other than a BigInt, or of a Date; `None` for a BigInt
/// or another object.
fn primitive_number(value: Json) -> Option<f64> {
    let value = reflection::std_json_primitive_value(value);
    if let Some(number) = json_number(value) {
        return Some(number.as_f64());
    }
    Some(match tag(value) {
        UNDEFINED | ABSENT => f64::NAN,
        // A JSON string node is its string header.
        STRING => unsafe { std_string_to_number(value) },
        NULL => 0.0,
        BOOLEAN => f64::from(unsafe { word(value, 8) }),
        VIEW => return view::date_time(value),
        _ => return None,
    })
}

fn invalid_number(value: Json) {
    match tag(value) {
        BIGINT => perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::BigIntToNumber)),
        SYMBOL => {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot convert a Symbol value to a number")
        }
        _ => raise(TYPE_ERROR, static_text!(descriptor::NOT_NUMBER)),
    }
}

/// ToNumber through built-in methods. None after a raise.
fn json_to_number(value: Json, inherited: bool) -> Option<f64> {
    if let Some(number) = primitive_number(value) {
        return Some(number);
    }
    if !is_object(value) {
        invalid_number(value);
        return None;
    }
    let text = reflection::builtin_string_with(value, inherited);
    (!text.is_null()).then(|| unsafe { std_string_to_number(text) })
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_to_number(value: *mut u8) -> f64 {
    json_to_number(value, true).unwrap_or_default()
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_to_number_plain(value: *mut u8) -> f64 {
    json_to_number(value, false).unwrap_or_default()
}

/// `Number(value)` of a JSON value: ToNumber, except that a BigInt converts to a number.
/// # Safety
/// `value` must be a JSON node or null.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_number_call(value: *mut u8) -> f64 {
    if tag(value) == BIGINT {
        return unsafe { crate::integers::std_bigint_to_number(pointer(value, 8).cast()) };
    }
    unsafe { std_json_to_number(value) }
}

/// ECMAScript ToNumber, which rejects a BigInt, as a typed array element or a typed array
/// method argument does. `None` once the conversion has raised.
pub(crate) fn to_number(value: Json) -> Option<f64> {
    let number = primitive_number(value);
    if number.is_none() {
        invalid_number(value);
    }
    number
}

/// A checked JSON number at a typed boundary.
///
/// # Safety
/// `value` is null (undefined) or a live JSON node.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_require_number(value: *mut u8) -> f64 {
    if let Some(number) = json_number(value) {
        return number.as_f64();
    }
    raise(TYPE_ERROR, static_text!(descriptor::NOT_NUMBER));
    0.0
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_i64(value: Json, width: u32) -> i64 {
    match width {
        32 => i64::from(json_integer::<i32>(value)),
        64 => json_integer(value),
        _ => {
            raise(TYPE_ERROR, static_text!(descriptor::SCHEMA_MISMATCH));
            0
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_u64(value: Json) -> u64 {
    json_integer(value)
}

/// A JSON string used as `string`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_string(value: *mut u8) -> *mut u8 {
    if !expected(value, STRING, static_text!("JSON value is not a string")) {
        return from_static(static_text!(""));
    }
    // A JSON string node is its string header.
    value
}

/// A JSON boolean used as `boolean`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_to_bool(value: *mut u8) -> u32 {
    if !expected(value, BOOLEAN, static_text!("JSON value is not a boolean")) {
        return 0;
    }
    unsafe { word(value, 8) }
}

#[inline(never)]
fn value_class(value: Json) -> Option<ValueClass> {
    ValueClass::from_tag(tag(value))
}

/// ECMAScript truthiness of a dynamic value.
#[unsafe(no_mangle)]
#[inline(never)]
pub(crate) extern "C" fn std_json_truthy(value: *mut u8) -> u32 {
    let class = value_class(value).expect("JSON tag");
    if let Some(truth) = class.constant_truth() {
        return u32::from(truth);
    }
    unsafe {
        match class {
            ValueClass::Number => {
                let n = json_number(value).unwrap().as_f64();
                u32::from(n != 0.0 && !n.is_nan())
            }
            ValueClass::Boolean => word(value, 8),
            ValueClass::String => u32::from(word(value, 12) != 0),
            ValueClass::BigInt => {
                u32::from(!(&*pointer(value, 8).cast::<crate::integers::Integer>()).is_zero())
            }
            _ => unreachable!("constant truth value"),
        }
    }
}

fn type_of(value: Json) -> perry_rt_sys::json::TypeOf {
    value_class(value).unwrap_or(ValueClass::Object).type_of()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_type_of(value: Json) -> Json {
    from_static(type_of(value).text())
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_type_tag(value: Json) -> u32 {
    type_of(value) as u32
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_array(value: *mut u8) -> u32 {
    u32::from(view::array_length(value).is_some())
}

/// Whether a JSON node is the explicit `null` value, distinct from an absent property.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_null(value: *mut u8) -> u32 {
    u32::from(tag(value) == NULL)
}

/// Add a value under `key` to an object, or append it to an array.
fn append(container: *mut u8, value: *mut u8, key: *mut u8) {
    if tag(container) == OBJECT {
        properties::put_member(container, key, value, member::ENUMERABLE);
    } else {
        unsafe { object::push(container, element_value(value)) }
    }
}

/// An array element for `value`: the hole node for an absent value.
fn element_value(value: Json) -> Json {
    if tag(value) == ABSENT {
        object::hole()
    } else {
        data(value)
    }
}

fn index_digits(index: u32, digits: &mut [u8; 66]) -> &[u8] {
    perry_rt_sys::number::format_integer(u64::from(index), false, 10, digits)
}

fn index_text(index: u32) -> *mut u8 {
    crate::runtime::from_bytes(index_digits(index, &mut [0; 66]))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iterator_result(value: Json, done: bool) -> Json {
    object::iterator_result(value, done)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_object() -> *mut u8 {
    new_node(OBJECT)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_spread_properties(object: *mut u8, source: *mut u8) {
    if source.is_null() || std_json_is_null(source) != 0 {
        return;
    }
    for key in own_keys(source, Keys::EnumerableProperties).values() {
        // Every key is an own STRING or SYMBOL key, so skip both ToPropertyKey and prototypes.
        let value = properties::own_entry(source, unsafe { properties::Name::of(key) })
            .filter(|entry| entry.is_data())
            .map_or(core::ptr::null_mut(), Entry::value);
        properties::put_member(object, key, value, member::ENUMERABLE);
    }
}

/// `key: value` in an object literal with spreads.
///
/// # Safety
/// `key` must be a `STRING` or `SYMBOL` node.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_set(object: *mut u8, key: *mut u8, value: *mut u8) {
    append(object, value, key);
}

/// Initialize own data properties on the fresh native array before publishing it.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_regex_properties(array: Json, index: f64, input: Json, groups: Json) {
    let object = crate::weak::native_properties::<true>(array);
    append(object, std_json_from_number(index), string_node(b"index"));
    append(object, input, string_node(b"input"));
    append(object, groups, string_node(b"groups"));
}

/// A number as a JSON value.
pub(crate) fn std_json_from_number(value: f64) -> *mut u8 {
    numeric_node(Number::Float(value))
}

fn native_view(origin: u32, schema: u32) -> Json {
    let value = scalar_node(VIEW, origin);
    unsafe { set_word(value, 12, schema) };
    value
}

/// A scalar or reference node with a single-word payload; booleans are shared.
#[unsafe(export_name = "std_json_from_scalar")]
pub(crate) extern "C" fn scalar_node(kind: u32, payload: u32) -> Json {
    if kind == BOOLEAN {
        return object::boolean(payload != 0);
    }
    let node = new_node(kind);
    unsafe { set_word(node, 8, payload) };
    node
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_require_coercible(value: Json) {
    checked(value, Access::Object);
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_check_object(value: *mut u8) {
    if !is_object(value) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Expected an object");
    }
}

/// Check the container before a closed schema reads its declared fields.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_require_object(value: *mut u8) {
    expected(value, OBJECT, static_text!("JSON value is not an object"));
}

/// The length of a checked JSON array, for indexed traversal; 0 after a type error.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_length(value: *mut u8) -> u32 {
    if !expected(value, ARRAY, static_text!("JSON value is not an array")) {
        return 0;
    }
    unsafe { object::length(value) }
}

/// Element `index` of an array, null past its end: a hole is the `ABSENT` node and a
/// present `undefined` an `UNDEFINED` node, so decoders can read every element's kind.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_element(value: *mut u8, index: u32) -> *mut u8 {
    unsafe {
        if index >= object::length(value) {
            return core::ptr::null_mut();
        }
        own_array_element(value, index).map_or_else(object::hole, properties::materialized)
    }
}
