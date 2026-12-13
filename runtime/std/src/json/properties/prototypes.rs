//! Built-in prototype registry, prototype chain traversal, and `Object.prototype.toString`.
use super::*;
use core::ptr::{NonNull, null_mut};
use core::sync::atomic::{AtomicPtr, Ordering::Relaxed};
use perry_rt_sys::collections::{IteratorView, STRING_ITERATOR};
use perry_rt_sys::layout::exception::{DOM_EXCEPTIONS, is};

static REGISTRY: AtomicPtr<u8> = AtomicPtr::new(null_mut());
static TO_STRING_TAG: AtomicPtr<u8> = AtomicPtr::new(null_mut());
static TYPED_ARRAY_TAG_GETTER: AtomicPtr<u8> = AtomicPtr::new(null_mut());

/// The class name of `value`. Not inlined: each inlined copy of its name table lands in the
/// data section, which every program copies whole.
#[inline(never)]
fn brand(value: Json) -> &'static [u8] {
    unsafe {
        let code = match word(value, 0) {
            VIEW => match word(pointer(value, 12), 0) {
                descriptor::JSON_BYTES => return b"Uint8Array",
                descriptor::JSON_INT32_ARRAY => return b"Int32Array",
                descriptor::JSON_BUFFER => return b"ArrayBuffer",
                descriptor::JSON_DATA_VIEW => return b"DataView",
                descriptor::JSON_DATE => return b"Date",
                descriptor::JSON_OPAQUE => {
                    return crate::runtime::bytes(pointer(pointer(value, 12), 4));
                }
                descriptor::JSON_PROMISE => return b"Promise",
                descriptor::JSON_WEAK_COLLECTION => {
                    let collection = &*pointer(value, 8).cast::<crate::weak::Collection>();
                    return if collection.is_set {
                        b"WeakSet"
                    } else {
                        b"WeakMap"
                    };
                }
                descriptor::JSON_REGEX => return b"RegExp",
                descriptor::JSON_MAP => return b"Map",
                descriptor::JSON_SET => return b"Set",
                descriptor::ARRAY | descriptor::JSON_TUPLE => return b"Array",
                kind => kind,
            },
            ITERATOR => word(value, 4),
            STRING => return b"String",
            SYMBOL => return b"Symbol",
            BOOLEAN => return b"Boolean",
            BIGINT => return b"BigInt",
            NUMBER | INT64 | UINT64 => return b"Number",
            FUNCTION => return b"Function",
            ARRAY => return b"Array",
            EXCEPTION => return b"Error",
            _ => return b"Object",
        };
        match code {
            STRING_ITERATOR => b"String Iterator",
            _ => IteratorView::from_descriptor(code)
                .map_or("Object", IteratorView::brand)
                .as_bytes(),
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_install_to_string_tag(symbol: Json, typed_array_getter: Json) {
    TO_STRING_TAG.store(symbol, Relaxed);
    if !typed_array_getter.is_null() && tag(typed_array_getter) != UNDEFINED {
        TYPED_ARRAY_TAG_GETTER.store(typed_array_getter, Relaxed);
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_bytes_to_string_tag(value: Json) -> Json {
    if view::typed_array_length(value).is_some() {
        string_node(brand(value))
    } else {
        null_mut()
    }
}

#[inline(always)]
pub(in crate::json) fn object_to_string(value: Json, check_proto: bool) -> *mut u8 {
    let mut has_tag_registry = false;
    let mut builtin_bytes_tag = false;
    let custom: Option<*mut u8> = if check_proto && !value.is_null() && is_object(value) {
        let sym = TO_STRING_TAG.load(Relaxed);
        if !sym.is_null() {
            has_tag_registry = true;
            let name = unsafe { Name::of(sym) };
            let mut found = None;
            for holder in ancestors(value) {
                let storage = existing_storage(holder);
                if let Some(member) = own(storage, name) {
                    let entry = Entry::member(storage, member);
                    if entry.attributes & ACCESSOR == 0 {
                        let tag_val = entry.value();
                        found = (tag(tag_val) == STRING).then_some(tag_val);
                    } else {
                        let getter = TYPED_ARRAY_TAG_GETTER.load(Relaxed);
                        if !getter.is_null()
                            && entry.value() == getter
                            && view::typed_array_length(value).is_some()
                        {
                            builtin_bytes_tag = true;
                        }
                    }
                    break;
                }
            }
            found
        } else {
            None
        }
    } else {
        None
    };
    let tag_bytes = if builtin_bytes_tag {
        brand(value)
    } else if let Some(tag_val) = custom {
        string_bytes(tag_val)
    } else if value.is_null() || tag(value) == UNDEFINED {
        b"Undefined".as_slice()
    } else if tag(value) == NULL {
        b"Null".as_slice()
    } else {
        // Opaque labels only select prototypes. A visible tag comes from Symbol.toStringTag.
        match tag(value) {
            VIEW => match unsafe { word(pointer(value, 12), 0) } {
                descriptor::JSON_OPAQUE | descriptor::JSON_PROMISE => b"Object".as_slice(),
                descriptor::JSON_DATE
                | descriptor::JSON_REGEX
                | descriptor::ARRAY
                | descriptor::JSON_TUPLE => brand(value),
                _ if has_tag_registry => b"Object".as_slice(),
                _ => brand(value),
            },
            ITERATOR if has_tag_registry => b"Object".as_slice(),
            OBJECT if unsafe { word(value, NODE_FLAGS) } & perry_rt_sys::json::ARGUMENTS != 0 => {
                b"Arguments".as_slice()
            }
            OBJECT if view::array_length(value).is_some() => b"Array".as_slice(),
            _ => brand(value),
        }
    };
    if custom.is_none() && tag_bytes == b"Object" {
        return from_static(static_text!("[object Object]"));
    }
    // SAFETY: an ASCII frame around a UTF-8 class name or tag.
    unsafe { class_text(tag_bytes).into_string() }
}

/// `[object <class>]`, built from the one `[object Object]` constant.
#[inline(always)]
pub(in crate::json) fn class_text(class: &[u8]) -> crate::runtime::Buffer {
    const OBJECT_TAG: &[u8] = b"[object Object]";
    let mut text = crate::runtime::Buffer::new();
    text.extend_from_slice(&OBJECT_TAG[..8]);
    text.extend_from_slice(class);
    text.push(OBJECT_TAG[14]);
    text
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_object_to_string(value: Json) -> *mut u8 {
    object_to_string(value, true)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_object_to_string_plain(value: Json) -> *mut u8 {
    object_to_string(value, false)
}

/// Whether `value`'s prototype is `null`, as `Object.create(null)` sets it.
pub(in crate::json) fn has_null_prototype(value: Json) -> bool {
    let storage = existing_storage(value);
    !storage.is_null() && tag(unsafe { pointer(storage, PROTOTYPE_OFFSET) }) == NULL
}

/// The prototype the registry holds for the built-in class `name`. Not inlined: each caller
/// would copy the registry lookup.
#[inline(never)]
pub(super) fn builtin_prototype(name: &[u8]) -> Json {
    let registry = REGISTRY.load(Relaxed);
    if registry.is_null() {
        return registry;
    }
    let (leaf, fresh) = prototype_chain(registry, name);
    if fresh {
        let (function, generator) = match name {
            b"%GeneratorFunction%" => (leaf, prototype_chain(registry, b"Generator").0),
            b"%AsyncGeneratorFunction%" => (leaf, prototype_chain(registry, b"AsyncGenerator").0),
            b"Generator" => (prototype_chain(registry, b"%GeneratorFunction%").0, leaf),
            b"AsyncGenerator" => (
                prototype_chain(registry, b"%AsyncGeneratorFunction%").0,
                leaf,
            ),
            _ => return leaf,
        };
        put_member(function, keys::PROTOTYPE.node(), generator, READ_ONLY);
        put_member(generator, keys::CONSTRUCTOR.node(), function, READ_ONLY);
    }
    leaf
}

fn prototype_chain(registry: Json, mut name: &[u8]) -> (Json, bool) {
    let (leaf, fresh) = prototype_entry(registry, name);
    let mut created = fresh;
    let mut child = leaf;
    while created {
        name = match name {
            b"Function" => b"Object",
            b"Uint8Array" | b"Int32Array" => b"%TypedArray%",
            b"Generator" | b"Array Iterator" | b"String Iterator" | b"Set Iterator"
            | b"Map Iterator" => b"%Iterator%",
            b"AsyncGenerator" => b"%AsyncIterator%",
            b"%GeneratorFunction%" | b"%AsyncFunction%" | b"%AsyncGeneratorFunction%" => {
                b"Function"
            }
            name if name != b"Error" && error_class(name).is_some() => b"Error",
            _ => break,
        };
        let (parent, new) = prototype_entry(registry, name);
        // Only a newly registered prototype gets its default parent.
        unsafe { set_word(storage(child), PROTOTYPE_OFFSET, address(parent)) };
        child = parent;
        created = new;
    }
    (leaf, fresh)
}

/// The registered prototype and whether this lookup created it.
fn prototype_entry(registry: Json, name: &[u8]) -> (Json, bool) {
    let stored = object_member(registry, name);
    if !stored.is_null() {
        return (stored, false);
    }
    let result = if name == b"Function" {
        reflection::std_json_closure(function::PROTOTYPE, null_mut(), 0, null_mut())
    } else {
        object::new_object(null_mut())
    };
    // `Array.prototype` is itself an array, with no elements.
    let flags = match name {
        b"Array" => INTRINSIC | ARRAY_PROTOTYPE,
        _ => INTRINSIC,
    };
    // SAFETY: an `OBJECT` or `FUNCTION` has a flags word.
    unsafe { set_word(result, NODE_FLAGS, flags) };
    // The name may live in a temporary buffer, so the key is a copy.
    // SAFETY: a copy of UTF-8 bytes.
    let key = unsafe { crate::runtime::Buffer::join([name], b"").into_string() };
    put_member(registry, key, result, 0);
    if let Some(dom) = error_class(name) {
        seed_error_prototype(result, key, dom);
    }
    // A prototype made after the built-ins were frozen is frozen as the registry is.
    if crate::weak::is_frozen(registry) {
        crate::weak::freeze_node(result);
    }
    (result, true)
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_builtin_prototype(name: *mut u8) -> Json {
    builtin_prototype(unsafe { crate::runtime::bytes(name) })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_install_prototypes(registry: Json) -> Json {
    REGISTRY.store(registry, Relaxed);
    let object = builtin_prototype(b"Object");
    unsafe {
        set_word(object, PROTOTYPE_OFFSET, address(new_node(NULL)));
    }
    let global = new_node(OBJECT);
    // As under `node --frozen-intrinsics`, `globalThis` is read-only and permanent.
    put_member(
        global,
        keys::GLOBAL_THIS.node(),
        global,
        READ_ONLY | PERMANENT,
    );
    global
}

/// Gives `object`, which no code holds yet, the prototype `parent` once that is an object or
/// null: a class's prototype or constructor, or a built-in prototype.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_link_prototype(object: Json, parent: Json) {
    let target = storage(object);
    if prototype_value(parent) && !target.is_null() {
        // SAFETY: `target` is the live property storage of `object`.
        unsafe { set_word(target, PROTOTYPE_OFFSET, address(parent)) };
    }
}

/// The object of a `super(...)` call to `parent`: a built-in constructor makes it as for
/// `new.target`, with the receiver's prototype `prototype`, which an object without property
/// storage, such as a Date, cannot take. Another parent's object stays as that parent returned
/// it.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_super_result(
    instance: Json,
    prototype: Json,
    parent: Json,
) -> Json {
    // SAFETY: a `FUNCTION` node has a kind word.
    if tag(parent) == FUNCTION
        && unsafe { word(parent, function::CONSTRUCTIBLE) } >= function::BUILTIN_CONSTRUCTOR
    {
        if storage(instance).is_null() {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::FixedValue));
        }
        std_json_link_prototype(instance, prototype);
    }
    instance
}

/// Freezes the built-in objects as `node --frozen-intrinsics` does: every prototype of the
/// registry and every constructor and namespace `global` holds, with the objects and functions
/// their own members hold (methods, accessors and a constructor's statics). `global` stays
/// extensible. The override members first get the getters and setters `overrides` lists, if a
/// program can show them.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_freeze_intrinsics(global: Json, overrides: Json) {
    let registry = REGISTRY.load(Relaxed);
    install_overrides(overrides);
    freeze_members(registry, global, 2);
    freeze_members(global, global, 2);
    crate::weak::freeze_node(registry);
}

/// The override members ([is_override]) of the built-in prototypes, each as its prototype, key
/// and value, for which `runtime.ts` makes the getters and setters.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_override_members() -> Json {
    let mut list = crate::runtime::ReferenceArray::with_capacity(0);
    for (_, registered) in members(REGISTRY.load(Relaxed)) {
        let prototype = registered.data();
        let properties = existing_storage(prototype);
        for (member, entry) in members(properties) {
            // A constructor's place that no constructor took is no property.
            if is_override(prototype, entry.attributes) && tag(entry.data()) != ABSENT {
                list.push(prototype);
                // SAFETY: `member` belongs to the prototype’s property storage.
                list.push(unsafe { object::key(properties, member) });
                list.push(entry.data());
            }
        }
    }
    list.finish()
}

/// Freezes the objects and functions other than `global` that the own members of `holder`
/// hold, and, `depth` levels down, those that theirs hold.
pub(super) fn freeze_members(holder: Json, global: Json, depth: u32) {
    let storage = match tag(holder) {
        OBJECT => holder,
        // SAFETY: a live `FUNCTION` node holds its properties object or null.
        FUNCTION => unsafe { pointer(holder, function::PROPERTIES) },
        _ => return,
    };
    if depth == 0 || tag(storage) != OBJECT {
        return;
    }
    // SAFETY: `storage` is a live `OBJECT` node.
    for member in unsafe { object::members(storage) } {
        let slot = unsafe { object::slot(storage, member) };
        for value in [data(slot), setter(slot)] {
            if value != global && crate::weak::freeze_node(value) {
                freeze_members(value, global, depth - 1);
            }
        }
    }
}

/// Installs `value` as the built-in member `name` of the object at `home` in `global`, with the
/// attribute `flags`: an accessor's getter, or an enumerable data property. An undefined `value`
/// installs a member whose value no code reads, which only its presence and attributes show, as
/// for the `constructor` of a global constructor's prototype. A constructor whose name starts
/// with `%`, such as `%TypedArray%`, is no global binding: its prototype's `constructor` holds it.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_install_builtin(
    global: Json,
    home: *mut u8,
    name: Json,
    value: Json,
    flags: u32,
) {
    let home = unsafe { crate::runtime::bytes(home) };
    let constructor = home.is_empty().then(|| string_bytes(name));
    let prototype_home = home.strip_suffix(b".prototype");
    // The prototype that holds the member, or whose `constructor` does.
    let prototype = (constructor.or(prototype_home))
        .or_else(|| home.starts_with(b"%").then_some(home))
        .map(builtin_prototype);
    let object = match (prototype, constructor) {
        (Some(proto), Some(constructor)) => {
            // A global function is a class whose prototype exists even where `new` is
            // unsupported.
            if !value.is_null() {
                std_json_define(value, keys::PROTOTYPE.node(), proto, null_mut(), PERMANENT);
            }
            put_member(storage(proto), keys::CONSTRUCTOR.node(), value, 0);
            if constructor.starts_with(b"%") {
                return;
            }
            global
        }
        // A global function that is no class, such as `parseInt`.
        (None, Some(_)) => global,
        (Some(proto), None) if prototype_home.is_none() => object_member(proto, b"constructor"),
        (Some(proto), None) => proto,
        (None, None) => object_member(global, home),
    };
    std_json_define(object, name, value, null_mut(), flags);
}

pub(super) fn prototype(value: Json) -> Json {
    if matches!(tag(value), NULL | UNDEFINED | ABSENT) {
        return null_mut();
    }
    prototype_from_storage(value, existing_storage(value))
}

/// Whether a change replaced the prototype [default_prototype] gives `value`.
pub(super) fn replaced(value: Json) -> bool {
    NonNull::new(existing_storage(value))
        .is_some_and(|storage| !unsafe { pointer(storage.as_ptr(), PROTOTYPE_OFFSET) }.is_null())
}

pub(super) fn prototype_from_storage(value: Json, storage: Json) -> Json {
    NonNull::new(storage)
        .and_then(|object| NonNull::new(unsafe { pointer(object.as_ptr(), PROTOTYPE_OFFSET) }))
        .map_or_else(|| default_prototype(value), NonNull::as_ptr)
}

/// The prototype of `value` that no change replaced: its class's, and for an error its kind's.
fn default_prototype(value: Json) -> Json {
    if tag(value) != EXCEPTION {
        return builtin_prototype(brand(value));
    }
    // SAFETY: an error view holds its error, whose first word is its kind, at 8.
    let kind = unsafe { word(pointer(value, 8), 0) };
    let mut name = crate::runtime::Buffer::new();
    match perry_rt_sys::layout::exception::error_stem(kind) {
        _ if is(DOM_EXCEPTIONS, kind) => name.extend_from_slice(b"DOMException"),
        Some(stem) => name.extend_from_slice(stem.as_bytes()),
        None => {}
    }
    if !is(DOM_EXCEPTIONS, kind) {
        name.extend_from_slice(b"Error");
    }
    builtin_prototype(name.as_slice())
}

/// For the name of a built-in error class, whether it is `DOMException`.
fn error_class(name: &[u8]) -> Option<bool> {
    if name == b"DOMException" {
        return Some(true);
    }
    error_kind(name).map(|_| false)
}

/// The kind of the native error class `name`, such as `TypeError`.
pub(in crate::json) fn error_kind(name: &[u8]) -> Option<u32> {
    let stem = name.strip_suffix(b"Error")?;
    (0..u32::BITS)
        .filter(|&kind| !is(DOM_EXCEPTIONS, kind))
        .find(|&kind| {
            perry_rt_sys::layout::exception::error_stem(kind)
                .is_some_and(|known| known.as_bytes() == stem)
        })
}

/// Makes the new prototype `object` of the error class `name` hold what Node's holds before its
/// methods: a place for its constructor, which keeps its position once installed, and unless it
/// is `DOMException`'s, whose getters read each error, its `name` and empty `message`.
fn seed_error_prototype(object: Json, name: Json, dom: bool) {
    put_member(object, keys::CONSTRUCTOR.node(), object::hole(), 0);
    if !dom {
        put_member(object, string_node(b"name"), name, 0);
        put_member(object, string_node(b"message"), string_node(b""), 0);
    }
}

/// What the prototype chain of `array` holds at `index`, which the array itself lacks, as
/// [[Get]] reads it without calling a getter. Keys compare with the index's digits, so the walk
/// parses no key.
pub(in crate::json) fn inherited_element(array: Json, index: u32) -> Json {
    if view::typed_array_length(array).is_some() {
        return null_mut();
    }
    let mut digits = [0; 66];
    let name = Name::from_bytes(index_digits(index, &mut digits));
    for holder in ancestors(prototype(array)) {
        if view::typed_array_length(holder).is_some() {
            return view::own_element(holder, index).unwrap_or(null_mut());
        }
        if tag(holder) == ARRAY || view::array_length(holder).is_some() {
            if let Some(value) = view::own_element(holder, index) {
                return value;
            }
            continue;
        }
        let storage = existing_storage(holder);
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

pub(in crate::json) fn ancestors(value: Json) -> impl Iterator<Item = Json> {
    core::iter::successors(NonNull::new(value), |p| NonNull::new(prototype(p.as_ptr())))
        .map(NonNull::as_ptr)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_has_prototype(value: Json, target: Json) -> bool {
    is_object(value) && ancestors(prototype(value)).any(|p| identity(p) == identity(target))
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_has_brand(value: Json, name: *mut u8) -> bool {
    !value.is_null() && brand(value) == unsafe { crate::runtime::bytes(name) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_instanceof(value: Json, name: *mut u8) -> bool {
    let name = unsafe { crate::runtime::bytes(name) };
    if REGISTRY.load(Relaxed).is_null() {
        return is_object(value) && (name == b"Object" || brand(value) == name);
    }
    std_json_has_prototype(value, builtin_prototype(name))
}

/// Whether `parent` is an object or null, which a prototype must be; otherwise raises Node's
/// TypeError.
pub(super) fn prototype_value(parent: Json) -> bool {
    if is_object(parent) || tag(parent) == NULL {
        return true;
    }
    raise_with_value(Message::PrototypeValue, parent);
    false
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_get_prototype(value: Json) -> Json {
    if !checked(value, Access::Object) {
        return null_mut();
    }
    NonNull::new(prototype(value)).map_or_else(|| new_node(NULL), NonNull::as_ptr)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_set_prototype(value: Json, parent: Json) -> Json {
    if nullish(value).is_some() {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::SetPrototypeTarget));
        return value;
    }
    set_prototype(value, parent, true);
    value
}

/// `Reflect.setPrototypeOf` of an object: false where `Object.setPrototypeOf` throws because of
/// its target.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_reflect_set_prototype(value: Json, parent: Json) -> bool {
    set_prototype(value, parent, false)
}

/// [[SetPrototypeOf]] of `value` to `parent`, which must be an object or null: whether the
/// prototype of `value` is `parent` now. A change that a non-extensible `value` or a cycle
/// refuses raises when `throw` holds, else returns false. A primitive keeps its prototype, and
/// a change to a statically typed value without property storage raises.
fn set_prototype(value: Json, parent: Json, throw: bool) -> bool {
    if !prototype_value(parent) {
        return false;
    }
    let current = prototype(value);
    if identity(current) == identity(parent) || tag(current) == NULL && tag(parent) == NULL {
        return true;
    }
    if crate::weak::integrity(value) != Integrity::Extensible {
        if throw {
            // SAFETY: the rendering and the message are live strings.
            let text = unsafe {
                let object = crate::runtime::bytes(object_to_string(value, true));
                let suffix = messages::text(Message::NotExtensible).as_str().as_bytes();
                crate::runtime::Buffer::join([object, suffix], b"").into_string()
            };
            perry_rt_sys::raise_string(TYPE_ERROR, text);
        }
        return false;
    }
    // Compiled array methods dispatch through the intrinsic prototype.
    let target = if view::native_schema(value, &[descriptor::ARRAY]).is_some() {
        null_mut()
    } else {
        storage(value)
    };
    if target.is_null() {
        if !is_object(value) {
            return true;
        }
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::FixedValue));
        return false;
    }
    if ancestors(parent).any(|p| identity(p) == identity(value)) {
        if throw {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cyclic __proto__ value");
        }
        return false;
    }
    unsafe {
        set_word(target, PROTOTYPE_OFFSET, address(parent));
    }
    true
}
