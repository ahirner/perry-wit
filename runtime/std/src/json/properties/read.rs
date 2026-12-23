use super::{
    prototypes::{default_prototype, explicit_prototype},
    *,
};

/// A guest graph node. A null pointer represents JavaScript undefined.
pub(crate) type Json = *mut u8;

pub(crate) fn is_object(kind: u32) -> bool {
    use perry_rt_sys::json::ValueClass;
    matches!(
        ValueClass::from_tag(kind),
        Some(ValueClass::Object | ValueClass::Function)
    )
}

pub(crate) fn nullish(kind: u32) -> Option<&'static str> {
    Some(perry_rt_sys::json::Absent::from_json(kind)?.text())
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(super) slot: Json,
    pub(crate) attributes: u32,
}

pub(crate) const ERROR_STACK: u32 = ACCESSOR | NATIVE_FIELD;

impl Entry {
    pub(crate) fn is_data(self) -> bool {
        self.attributes & ACCESSOR == 0
    }

    pub(super) fn is_error_stack(self) -> bool {
        !self.is_data() && self.attributes & NATIVE_FIELD != 0
    }

    /// The value as a property read sees it, unless a getter supplies it.
    pub(super) fn data_value(self) -> Option<Json> {
        self.is_data().then(|| member_value(self.slot))
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Read {
    Own,
    Data,
    Resolve,
}

impl Read {
    pub(crate) fn data(inherited: bool) -> Self {
        if inherited { Self::Data } else { Self::Own }
    }
}

/// The next object that a property lookup on `value` visits.
pub(super) fn prototype(value: Json) -> Json {
    if nullish(tag(value)).is_some() {
        return null_mut();
    }
    match explicit_prototype(value) {
        Some(parent) => parent,
        None => default_prototype(value),
    }
}

/// An object key can run user code. A nullish base fails before that conversion.
/// Primitive keys retain the key-specific errors in checked and settable.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_check_key_base(value: Json, key: Json, write: bool) {
    let Some(base) = nullish(tag(value)) else {
        return;
    };
    if is_object(tag(key)) {
        let prefix: &[u8] = if write {
            messages::text(Message::SetProperties).as_str().as_bytes()
        } else {
            b"Cannot read properties of "
        };
        let text = crate::runtime::Buffer::join([prefix, base.as_bytes()], b"");
        // SAFETY: Both parts are UTF-8 strings.
        perry_rt_sys::raise_string(TYPE_ERROR, unsafe { text.into_string() });
    }
}

pub(super) fn stored_entry(storage: Json, name: Name) -> Option<Entry> {
    let entry = Entry::member(storage, own(storage, name)?);
    if tag(entry.slot) == ABSENT {
        None
    } else {
        Some(entry)
    }
}

fn local(value: Json, name: Name) -> Option<Entry> {
    let kind = tag(value);
    let metadata =
        kind == FUNCTION && matches!(name.bytes(), Some(b"length" | b"name" | b"prototype"));
    let storage = if metadata {
        reflection::function_properties(value, null_mut())
    } else {
        existing_storage(value)
    };
    let mut attributes = ENUMERABLE;
    if let Some(entry) = stored_entry(storage, name) {
        if !matches!(kind, VIEW | ARRAY) || !entry.is_data() || entry.attributes & NATIVE_FIELD == 0
        {
            return Some(entry);
        }
        attributes = entry.attributes;
    }
    let slot = builtin_property(value, name.bytes()?)?;
    Some(Entry { slot, attributes })
}

/// The first holder of `name` on the prototype chain of `value`, as the chain is now.
#[inline(always)]
pub(super) fn lookup_holder(value: Json, name: Name, inherited: bool) -> Option<(Json, Entry)> {
    if !checked(value, Access::Read(name)) {
        return None;
    }
    let mut holder = value;
    while nullish(tag(holder)).is_none() {
        if let Some(entry) = local(holder, name) {
            return Some((holder, entry));
        }
        if !inherited || is_element(holder, name) {
            return None;
        }
        holder = prototype(holder);
    }
    None
}

fn part(slot: Json, offset: usize) -> Json {
    if tag(slot) == MEMBER {
        // SAFETY: a `MEMBER` slot holds a value and a setter.
        unsafe { pointer(slot, offset) }
    } else if offset == member::SETTER {
        null_mut()
    } else {
        slot
    }
}

/// A slot's value; for an accessor pair, its getter.
#[unsafe(export_name = "std_json_data")]
pub(crate) extern "C" fn data(slot: Json) -> Json {
    part(slot, member::VALUE)
}

pub(super) fn setter(slot: Json) -> Json {
    part(slot, member::SETTER)
}

pub(crate) fn member_value(slot: Json) -> Json {
    let value = data(slot);
    if matches!(tag(value), ABSENT | UNDEFINED) {
        null_mut()
    } else {
        value
    }
}

/// The getter (or with `write`, the setter) of an accessor pair a resolved access returned.
#[unsafe(export_name = "std_json_accessor")]
pub(crate) extern "C" fn accessor(pair: Json, write: bool) -> Json {
    if tag(pair) != MEMBER {
        return null_mut();
    }
    // SAFETY: a `MEMBER` slot holds a value and a setter.
    member_value(unsafe { pointer(pair, if write { member::SETTER } else { member::VALUE }) })
}

/// A miss leaves key conversion, virtual properties and getter calls to ordinary lookup.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_own_data(value: Json, key: Json) -> Json {
    if tag(value) != OBJECT || !matches!(tag(key), STRING | SYMBOL) {
        return null_mut();
    }
    let entry = stored_entry(value, key_from(key));
    entry.and_then(Entry::data_value).unwrap_or(null_mut())
}

// Specialize own-only reads without linking prototype traversal.
#[inline(always)]
pub(crate) fn read(value: Json, name: Name, mode: Read) -> Json {
    if tag(value) == SYMBOL && name.bytes() == Some(b"description") {
        return symbols::std_symbol_description(value);
    }
    let Some((holder, entry)) = lookup_holder(value, name, !matches!(mode, Read::Own)) else {
        return null_mut();
    };
    if let Some(data) = entry.data_value() {
        data
    } else if entry.is_error_stack() {
        entry.error_stack(holder)
    } else if matches!(mode, Read::Resolve) && !accessor(entry.slot, false).is_null() {
        entry.slot
    } else {
        null_mut()
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_property_read(value: Json, key: Json, resolve: bool) -> Json {
    let mode = if resolve { Read::Resolve } else { Read::Data };
    read(value, key_from(key), mode)
}
