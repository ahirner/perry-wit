//! Property definitions: ToPropertyDescriptor, and ValidateAndApplyPropertyDescriptor for
//! ordinary objects, arrays and byte views.
use super::attributes::{
    self, ArrayLengthTarget, Current, KindPatch, Patch, ResultKind, Transition,
};
use super::*;

/// `Object.create(parent)`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_create(parent: Json) -> Json {
    match prototype_value(parent) {
        true => new_object(parent),
        false => null_mut(),
    }
}

/// `Object.create(parent, descriptors)`, whose definitions only this form links.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_create_with(parent: Json, descriptors: Json) -> Json {
    let object = std_json_create(parent);
    if !object.is_null() && !descriptors.is_null() {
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
            if !descriptor(key).is_some_and(|desc| define(object, key, &desc, true)) {
                break;
            }
        }
    }
    object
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
            let entry = lookup(desc, Name::from_bytes(name));
            getter |= entry.is_some_and(|entry| !entry.is_data());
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
            // Frozen intrinsics turn the built-in `constructor` into an accessor, so V8 names the
            // descriptor as `Object.prototype.toString` does without calling a getter.
            let name = object_to_string(desc, true);
            raise_with(Message::AccessorAndValue, unsafe {
                crate::runtime::bytes(name)
            });
            return None;
        }
        Some(fields)
    }

    fn patch(&self, current: Option<(Entry, u32)>) -> Patch {
        let stored = current
            .filter(|&(_, attrs)| attrs & ACCESSOR == 0)
            .map(|(entry, _)| entry.value());
        self.patch_with_value(current, same_value(self.value, stored))
    }

    fn patch_with_value<V>(&self, current: Option<(Entry, u32)>, value: Option<V>) -> Patch<V> {
        let truthy = |flag| std_json_truthy(flag) != 0;
        let kind = if self.get.is_some() || self.set.is_some() {
            // An override member that no descriptor showed has functions no field can hold.
            let (cur_get, cur_set) = current
                .filter(|&(_, attrs)| attrs & ACCESSOR != 0)
                .and_then(|(entry, _)| entry.accessors())
                .unzip();
            KindPatch::Accessor {
                same_get: same_value(self.get, cur_get),
                same_set: same_value(self.set, cur_set),
            }
        } else if value.is_some() || self.writable.is_some() {
            KindPatch::Data {
                writable: self.writable.map(truthy),
                value,
            }
        } else {
            KindPatch::Generic
        };
        Patch {
            enumerable: self.enumerable.map(truthy),
            configurable: self.configurable.map(truthy),
            kind,
        }
    }
}

fn same_value(field: Option<Json>, stored: Option<Json>) -> Option<bool> {
    field.map(|value| stored.is_some_and(|old| reflection::std_json_same_value(value, old, true)))
}

fn current_from(entry: Option<(Entry, u32)>) -> Current {
    match entry {
        None => Current::Absent,
        Some((_, attrs)) if attrs & ACCESSOR != 0 => Current::Accessor {
            enumerable: attrs & ENUMERABLE != 0,
            configurable: attrs & PERMANENT == 0,
        },
        Some((_, attrs)) => Current::Data {
            enumerable: attrs & ENUMERABLE != 0,
            configurable: attrs & PERMANENT == 0,
            writable: attrs & READ_ONLY == 0,
        },
    }
}

fn attrs_from(enumerable: bool, configurable: bool, kind: ResultKind) -> u32 {
    let mut attrs = 0;
    if enumerable {
        attrs |= ENUMERABLE;
    }
    if !configurable {
        attrs |= PERMANENT;
    }
    match kind {
        ResultKind::Data { writable, .. } => {
            if !writable {
                attrs |= READ_ONLY;
            }
        }
        ResultKind::Accessor { .. } => attrs |= ACCESSOR,
    }
    attrs
}

/// A definition that ValidateAndApplyPropertyDescriptor refuses: false, after raising `message`
/// followed by `detail` where the caller throws, as DefinePropertyOrThrow does.
fn refuse(throw: bool, message: Message, detail: &[u8]) -> bool {
    if throw {
        raise_with(message, detail);
    }
    false
}

/// The integrity level that restricts the own property `name` of `value`: none for an element of
/// a byte view, which stays writable and configurable at every level.
pub(super) fn property_integrity(value: Json, name: Name) -> Integrity {
    match view::typed_array_length(value) {
        Some(length) if !matches!(element_key(name, length), ElementKey::Property) => {
            Integrity::Extensible
        }
        _ => crate::weak::integrity(value),
    }
}

/// [[DefineOwnProperty]] of a byte view element: only a writable, enumerable and configurable
/// data property, whose value converts as an element write does. False when refused or after
/// a raise.
fn define_element(
    elements: crate::bytes::Elements,
    name: &[u8],
    element: ElementKey,
    desc: &Descriptor,
    throw: bool,
) -> bool {
    let ElementKey::Element(index) = element else {
        return refuse(throw, Message::InvalidTypedArrayIndex, b"");
    };
    let current = Current::Data {
        enumerable: true,
        configurable: true,
        writable: true,
    };
    let patch = desc.patch(None);
    let ok = matches!(
        attributes::validate_and_apply(true, current, patch),
        Transition::NoOp
            | Transition::Apply {
                enumerable: true,
                configurable: true,
                kind: ResultKind::Data { writable: true, .. },
            }
    );
    if !ok {
        return refuse(throw, Message::RedefineProperty, name);
    }
    if let Some(value) = desc.value {
        let Some(number) = to_number(value) else {
            return false;
        };
        elements.set(index, number);
    }
    true
}

pub(super) struct ArrayTarget(pub(super) ArrayValue);

impl ArrayLengthTarget for ArrayTarget {
    fn len(&self) -> u32 {
        self.0.length()
    }

    fn length_writable(&self) -> bool {
        array_length_writable(self.0.value())
    }

    fn prefix_end(&self, end: u32) -> u32 {
        let ArrayValue::Json(array) = self.0 else {
            return end;
        };
        // SAFETY: a live ARRAY with an optional, finished property object.
        unsafe {
            let dense = object::dense_length(array);
            let graph = object::array_properties(array, false);
            if end <= dense || graph.is_null() {
                return end.min(dense);
            }
            object::last_index(graph, end).map_or(dense, |(i, _)| dense.max(i + 1))
        }
    }

    fn delete_element(&mut self, index: u32) -> bool {
        delete_array_element(self.0, index)
    }

    fn set_len(&mut self, new_len: u32) {
        self.0.set_length(new_len);
    }

    fn freeze_length(&mut self) {
        freeze_array_length(self.0.value());
    }
}

/// [[DefineOwnProperty]] of an array element or `length` via the verified descriptor and
/// `ArraySetLength` transitions. Ordinary writable/enumerable/configurable elements stay in the
/// dense buffer; exceptional descriptors and read-only `length` live in `storage(array)`.
fn define_array(
    array: ArrayValue,
    property: Json,
    name: Name,
    text: &[u8],
    key: ArrayKey,
    desc: &Descriptor,
    throw: bool,
) -> bool {
    let ArrayKey::Element(index) = key else {
        // ArraySetLength converts Desc.[[Value]] before descriptor validation.
        let new_len = match desc.value {
            Some(value) => match to_array_length(value) {
                Some(len) => Some(len),
                None => return false,
            },
            None => None,
        };
        let patch = desc.patch_with_value(None, new_len);
        return if attributes::array_set_length(&mut ArrayTarget(array), patch) {
            true
        } else {
            refuse(throw, Message::RedefineProperty, text)
        };
    };
    let old_len = array.length();
    if index >= old_len && !array_length_writable(array.value()) {
        return refuse(throw, Message::DefineNewProperty, b"");
    }
    let current_entry = own_entry(array.value(), name)
        .map(|entry| (entry, reported_attributes(array.value(), name, entry)));
    let level = crate::weak::integrity(array.value());
    let patch = desc.patch(current_entry);
    let (enumerable, configurable, kind) = match attributes::validate_and_apply(
        level == Integrity::Extensible,
        current_from(current_entry),
        patch,
    ) {
        Transition::NotExtensible => return refuse(throw, Message::DefineNewProperty, b""),
        Transition::CannotRedefine => return refuse(throw, Message::RedefineProperty, text),
        Transition::NoOp => return true,
        Transition::Apply {
            enumerable,
            configurable,
            kind,
        } => (enumerable, configurable, kind),
    };
    let attrs = attrs_from(enumerable, configurable, kind);
    let (data, setter) = match kind {
        ResultKind::Data { keep_value, .. } => {
            let value = if keep_value {
                current_entry.map_or(null_mut(), |(entry, _)| entry.value())
            } else {
                desc.value.unwrap_or(null_mut())
            };
            (value, null_mut())
        }
        ResultKind::Accessor { keep_get, keep_set } => {
            let (prior_get, prior_set) = current_entry
                .and_then(|(entry, _)| entry.accessors())
                .unzip();
            (
                if keep_get {
                    prior_get.unwrap_or(null_mut())
                } else {
                    desc.get.unwrap_or(null_mut())
                },
                if keep_set {
                    prior_set.unwrap_or(null_mut())
                } else {
                    desc.set.unwrap_or(null_mut())
                },
            )
        }
    };
    let existing = existing_storage(array.value());
    let prior = if existing.is_null() {
        None
    } else {
        own(existing, name)
    };
    if attrs == ENUMERABLE && prior.is_none() && array.store_dense(index, data) {
        return true;
    }
    array.hole(index);
    store(storage(array.value()), prior, property, data, setter, attrs);
    true
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_define_property(object: Json, key: Json, desc: Json) -> Json {
    if !is_object(object) {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DefinePropertyTarget));
    } else if let Some(desc) = Descriptor::read(desc) {
        define(object, key, &desc, true);
    }
    object
}

/// [[DefineOwnProperty]] of the object `object`, as Reflect.defineProperty runs it: whether the
/// definition took effect.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_reflect_define_property(
    object: Json,
    key: Json,
    desc: Json,
) -> bool {
    if !is_object(object) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Reflect.defineProperty called on non-object");
        return false;
    }
    Descriptor::read(desc).is_some_and(|desc| define(object, key, &desc, false))
}

/// [[DefineOwnProperty]] of a checked descriptor, which raises a refusal where `throw` is set
/// (DefinePropertyOrThrow); false when refused or after a raise.
fn define(object: Json, key: Json, desc: &Descriptor, throw: bool) -> bool {
    let property = unsafe { std_json_property_key(key) };
    let name = unsafe { Name::of(property) };
    if let Some(array) = ArrayValue::of(object)
        && let Some(text) = name.bytes()
        && let Some(element) = array_key(text)
    {
        return define_array(array, property, name, text, element, desc, throw);
    }
    if let Some(elements) = view::typed_elements(object)
        && let Some(text) = name.bytes()
        && let element @ (ElementKey::Element(_) | ElementKey::Invalid) =
            element_key(name, elements.length())
    {
        return define_element(elements, text, element, desc, throw);
    }
    let current_entry =
        own_entry(object, name).map(|entry| (entry, reported_attributes(object, name, entry)));
    let extensible = crate::weak::integrity(object) == Integrity::Extensible;
    let patch = desc.patch(current_entry);
    let (enumerable, configurable, kind) =
        match attributes::validate_and_apply(extensible, current_from(current_entry), patch) {
            Transition::NotExtensible => return refuse(throw, Message::DefineNewProperty, b""),
            Transition::CannotRedefine => {
                return refuse(throw, Message::RedefineProperty, key_text(name).as_slice());
            }
            Transition::NoOp => return true,
            Transition::Apply {
                enumerable,
                configurable,
                kind,
            } => (enumerable, configurable, kind),
        };
    let frozen = throw.then_some(Message::DefineNewProperty);
    let Some((holder, prior)) = target(object, name, frozen, false) else {
        return false;
    };
    let entry = prior.map(|member| Entry::member(holder, member));
    let mut attributes = attrs_from(enumerable, configurable, kind);
    let defines_accessor = desc.get.is_some() || desc.set.is_some();
    if let Some(existing) = entry
        && existing.attributes & NATIVE_FIELD != 0
        && !defines_accessor
        && desc.value.is_none()
    {
        attributes |= NATIVE_FIELD;
    }
    let (data, setter) = match kind {
        ResultKind::Accessor { keep_get, keep_set } => {
            if let Some(stack) = entry.filter(|entry| entry.is_error_stack()) {
                // An error's `stack` stays native until a definition gives it a function, which
                // keeps the other shared one.
                if keep_get && keep_set {
                    (data(stack.slot), null_mut())
                } else if let Some((getter, setter)) = stack.accessors() {
                    (desc.get.unwrap_or(getter), desc.set.unwrap_or(setter))
                } else {
                    perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::StackAccessors));
                    return false;
                }
            } else {
                let prior_get = entry.map_or(null_mut(), Entry::value);
                let prior_set = entry.map_or(null_mut(), |e| member_value(e.setter()));
                (
                    if keep_get {
                        prior_get
                    } else {
                        desc.get.unwrap_or(null_mut())
                    },
                    if keep_set {
                        prior_set
                    } else {
                        desc.set.unwrap_or(null_mut())
                    },
                )
            }
        }
        ResultKind::Data { keep_value, .. } => {
            let value = if keep_value {
                entry.map_or(null_mut(), Entry::value)
            } else {
                desc.value.unwrap_or(null_mut())
            };
            (value, null_mut())
        }
    };
    store_own(object, (holder, property, prior), data, setter, attributes)
}
