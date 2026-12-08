//! Property definitions: ToPropertyDescriptor, and ValidateAndApplyPropertyDescriptor for
//! ordinary objects, arrays and byte views.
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
}

/// A definition that ValidateAndApplyPropertyDescriptor refuses: false, after raising `message`
/// followed by `detail` where the caller throws, as DefinePropertyOrThrow does.
fn refuse(throw: bool, message: Message, detail: &[u8]) -> bool {
    if throw {
        raise_with(message, detail);
    }
    false
}

/// Whether a descriptor field is present and false.
fn fixed(field: Option<Json>) -> bool {
    field.is_some_and(|flag| std_json_truthy(flag) == 0)
}

/// The integrity level that restricts the own property `name` of `value`: none for an element of
/// a byte view, which stays writable and configurable at every level.
pub(super) fn property_integrity(value: Json, name: Name) -> Integrity {
    match view::bytes_length(value) {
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
    object: Json,
    name: &[u8],
    element: ElementKey,
    desc: &Descriptor,
    throw: bool,
) -> bool {
    let ElementKey::Element(index) = element else {
        return refuse(throw, Message::InvalidTypedArrayIndex, b"");
    };
    if desc.get.is_some()
        || desc.set.is_some()
        || fixed(desc.configurable)
        || fixed(desc.enumerable)
        || fixed(desc.writable)
    {
        return refuse(throw, Message::RedefineProperty, name);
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

/// [[DefineOwnProperty]] of an array element or the length, which ValidateAndApplyPropertyDescriptor
/// checks against the attributes the array's integrity level gives them: an element is
/// enumerable, writable unless frozen and configurable unless sealed, and the length is writable
/// unless frozen. A new element needs an extensible array and holds no other attributes than a
/// writable, enumerable and configurable data property. An array holds no attributes of its own
/// per property, so a descriptor that would change them raises [Message::ArrayAttributes]. False
/// when refused or after a raise.
fn define_array(
    array: ArrayValue,
    name: &[u8],
    key: ArrayKey,
    desc: &Descriptor,
    throw: bool,
) -> bool {
    let level = crate::weak::integrity(array.value());
    let truthy = |flag| std_json_truthy(flag) != 0;
    let accessor = desc.get.is_some() || desc.set.is_some();
    let write = |value| {
        write_array(
            array,
            key,
            value,
            throw.then_some(Message::DefineNewProperty),
        )
    };
    let current = match key {
        ArrayKey::Element(index) => match view::own_element(array.value(), index) {
            Some(current) => Some(current),
            None if level != Integrity::Extensible => {
                if throw {
                    perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DefineNewProperty));
                }
                return false;
            }
            None => {
                let set = |field: Option<Json>| field.is_some_and(truthy);
                if accessor
                    || !(set(desc.writable) && set(desc.enumerable) && set(desc.configurable))
                {
                    raise_with(Message::ArrayAttributes, name);
                    return false;
                }
                return write(desc.value.unwrap_or(null_mut()));
            }
        },
        ArrayKey::Length => None,
    };
    // ArraySetLength converts the length before it validates the descriptor.
    let same = match (desc.value, current) {
        (None, _) => true,
        (Some(value), Some(current)) => reflection::std_json_same_value(value, current, true),
        (Some(value), None) => match to_number(value).and_then(view::valid_length) {
            Some(length) => length == array.length(),
            None => return false,
        },
    };
    let writable = level != Integrity::Frozen;
    let (enumerable, configurable) = match key {
        ArrayKey::Length => (false, false),
        ArrayKey::Element(_) => (true, level <= Integrity::NonExtensible),
    };
    let differs =
        |field: Option<Json>, current: bool| field.is_some_and(|flag| truthy(flag) != current);
    if !configurable
        && (differs(desc.configurable, false)
            || differs(desc.enumerable, enumerable)
            || accessor
            || !writable && (differs(desc.writable, false) || !same))
    {
        return refuse(throw, Message::RedefineProperty, name);
    }
    if accessor
        || differs(desc.writable, writable)
        || differs(desc.enumerable, enumerable)
        || differs(desc.configurable, configurable)
    {
        raise_with(Message::ArrayAttributes, name);
        return false;
    }
    match desc.value {
        Some(value) if writable => write(value),
        _ => true,
    }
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
    Descriptor::read(desc).is_some_and(|desc| define(object, key, &desc, false))
}

/// [[DefineOwnProperty]] of a checked descriptor, which raises a refusal where `throw` is set
/// (DefinePropertyOrThrow); false when refused or after a raise.
fn define(object: Json, key: Json, desc: &Descriptor, throw: bool) -> bool {
    let property = unsafe { std_json_property_key(key) };
    let name = unsafe { Name::of(property) };
    if let Some(array) = ArrayValue::of(object)
        && let Key::String(text) = name.key()
        && let Some(element) = array_key(text)
    {
        return define_array(array, text, element, desc, throw);
    }
    if let Some(length) = view::bytes_length(object)
        && let Key::String(text) = name.key()
        && let element @ (ElementKey::Element(_) | ElementKey::Invalid) = element_key(name, length)
    {
        return define_element(object, text, element, desc, throw);
    }
    if let Some(current) = own_entry(object, name) {
        let attributes = reported_attributes(object, name, current);
        if attributes & PERMANENT != 0 {
            if !redefinable(current, attributes, desc) {
                let symbol;
                let text = if tag(property) == SYMBOL {
                    symbol = reflection::symbol_descriptive(property);
                    symbol.as_slice()
                } else {
                    unsafe { crate::runtime::bytes(property) }
                };
                return refuse(throw, Message::RedefineProperty, text);
            }
            // Every property of a frozen object is fixed, so the definition changes nothing.
            if crate::weak::is_frozen(object) {
                return true;
            }
        }
    }
    let Some(place @ (target, _, prior)) = destination_key(object, property, throw, false) else {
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
    let was_accessor = entry.is_some_and(|entry| entry.attributes & ACCESSOR != 0);
    let is_accessor = defines_accessor || was_accessor && value.is_none() && writable.is_none();
    // A data property that replaces an accessor is read-only unless the definition says not.
    let mut attributes = match entry {
        Some(entry) if was_accessor && !is_accessor => entry.attributes | READ_ONLY,
        Some(entry) => entry.attributes,
        None => READ_ONLY | PERMANENT,
    };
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
    let kept = entry.filter(|_| was_accessor == is_accessor);
    let prior_value = kept.map_or(null_mut(), Entry::value);
    if defines_accessor || value.is_some() {
        attributes &= !NATIVE_FIELD;
    }
    let (data, setter) = if let Some(stack) = kept.filter(|entry| entry.is_error_stack()) {
        // An error's `stack` stays native until a definition gives it a function, which keeps
        // the other shared one.
        if !defines_accessor {
            (data(stack.slot), null_mut())
        } else if let Some((getter, setter)) = stack.accessors() {
            (get.unwrap_or(getter), set.unwrap_or(setter))
        } else {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::StackAccessors));
            return false;
        }
    } else if is_accessor {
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

/// Whether `desc` may define the non-configurable property whose entry is `current` and whose
/// attributes are `attributes`, as ValidateAndApplyPropertyDescriptor allows: the property stays
/// non-configurable and keeps its enumerability and kind, and a read-only value or an accessor
/// pair stays the same.
fn redefinable(current: Entry, attributes: u32, desc: &Descriptor) -> bool {
    let truthy = |flag| std_json_truthy(flag) != 0;
    let set = |field: Option<Json>| field.is_some_and(truthy);
    let kept = |field: Option<Json>, stored: Json| {
        field.is_none_or(|value| reflection::std_json_same_value(value, stored, true))
    };
    let enumerable = attributes & ENUMERABLE != 0;
    !set(desc.configurable)
        && desc
            .enumerable
            .is_none_or(|flag| truthy(flag) == enumerable)
        && if attributes & ACCESSOR != 0 {
            // An override member that no descriptor showed has functions no field can hold.
            let (getter, setter) = current.accessors().unzip();
            let same = |field: Option<Json>, stored: Option<Json>| {
                stored.map_or(field.is_none(), |stored| kept(field, stored))
            };
            desc.value.is_none()
                && desc.writable.is_none()
                && same(desc.get, getter)
                && same(desc.set, setter)
        } else {
            desc.get.is_none()
                && desc.set.is_none()
                && (attributes & READ_ONLY == 0
                    || !set(desc.writable) && kept(desc.value, current.value()))
        }
}
