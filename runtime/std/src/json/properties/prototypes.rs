//! Built-in prototype registry, prototype chain traversal, and `Object.prototype.toString`.
use super::*;
use core::ptr::{NonNull, null_mut};
use core::sync::atomic::{AtomicPtr, Ordering::Relaxed};
use perry_rt_sys::builtin::Home;
use perry_rt_sys::collections::STRING_ITERATOR;
use perry_rt_sys::layout::exception::{DOM_EXCEPTIONS, Exception, error_statuses, is};

static REGISTRY: AtomicPtr<u8> = AtomicPtr::new(null_mut());
static TO_STRING_TAG: AtomicPtr<u8> = AtomicPtr::new(null_mut());
static TYPED_ARRAY_TAG_GETTER: AtomicPtr<u8> = AtomicPtr::new(null_mut());

/// The class name of `value`. Not inlined: each inlined copy of its name table lands in the
/// data section, which every program copies whole.
#[inline(never)]
fn brand(value: Json) -> &'static [u8] {
    let value = reflection::std_json_primitive_value(value);
    unsafe {
        let code = match word(value, 0) {
            VIEW => match word(pointer(value, 12), 0) {
                descriptor::JSON_OPAQUE => {
                    return crate::runtime::bytes(pointer(pointer(value, 12), 4));
                }
                descriptor::JSON_WEAK_COLLECTION => {
                    let collection = &*pointer(value, 8).cast::<crate::weak::Collection>();
                    return match collection.kind {
                        crate::weak::Kind::Set => b"WeakSet",
                        crate::weak::Kind::Map => b"WeakMap",
                    };
                }
                code => code,
            },
            ITERATOR => match word(value, 4) {
                STRING_ITERATOR => return Home::StringIteratorPrototype.name().as_bytes(),
                code => code,
            },
            STRING => return b"String",
            SYMBOL => return b"Symbol",
            BOOLEAN => return b"Boolean",
            BIGINT => return b"BigInt",
            NUMBER => return b"Number",
            FUNCTION => return b"Function",
            ARRAY => return b"Array",
            EXCEPTION => return b"Error",
            _ => return b"Object",
        };
        Home::view_brand(code).as_bytes()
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

/// `Symbol.toStringTag` in a program that installs it.
fn to_string_tag() -> Option<Name<'static>> {
    let symbol = NonNull::new(TO_STRING_TAG.load(Relaxed))?;
    // SAFETY: the installed symbol is live.
    Some(unsafe { Name::of(symbol.as_ptr()) })
}

/// Error messages use data tags without calling getters, including the ones Node
/// installs on frozen prototypes.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_receiver_label(value: Json) -> *mut u8 {
    let label = to_string_tag().and_then(|symbol| holder::string_label(value, symbol));
    if let Some(label) = label {
        // SAFETY: the label is a UTF-8 string.
        return unsafe { class_text(string_bytes(label)).into_string() };
    }
    object_to_string(value, false)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_receiver_label_plain(value: Json) -> *mut u8 {
    object_to_string(value, false)
}

#[inline(always)]
pub(in crate::json) fn object_to_string(value: Json, check_proto: bool) -> *mut u8 {
    let mut has_tag_registry = false;
    let mut builtin_bytes_tag = false;
    let mut custom = None;
    if check_proto && !value.is_null() && is_object(value) {
        let symbol = to_string_tag();
        has_tag_registry = symbol.is_some();
        if let Some(holder::Lookup::Found(_, entry)) =
            symbol.map(|symbol| holder::lookup_holder(value, symbol, true))
        {
            if let Some(tag_val) = entry.data_value() {
                custom = (tag(tag_val) == STRING).then_some(tag_val);
            } else {
                let getter = TYPED_ARRAY_TAG_GETTER.load(Relaxed);
                builtin_bytes_tag = !getter.is_null()
                    && entry.value() == getter
                    && view::typed_array_length(value).is_some();
            }
        }
    }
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
    explicit_prototype(value).is_some_and(|parent| tag(parent) == NULL)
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
        let Some(base) = Home::prototype_parent(name) else {
            break;
        };
        name = base.as_bytes();
        let (parent, new) = prototype_entry(registry, name);
        // Only a newly registered prototype gets its default parent.
        install_parent(child, parent);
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
    let result = match name {
        b"Function" => reflection::std_json_closure(function::PROTOTYPE, null_mut(), 0, null_mut()),
        b"Number" => reflection::std_json_to_object(std_json_from_number(0.0)),
        b"Boolean" => reflection::std_json_to_object(object::boolean(false)),
        b"String" => reflection::std_json_to_object(string_node(b"")),
        _ => object::new_object(null_mut()),
    };
    // `Array.prototype` is itself an array, with no elements.
    let flags = match name {
        b"Array" => INTRINSIC | ARRAY_PROTOTYPE,
        _ => INTRINSIC,
    };
    // SAFETY: an `OBJECT` or `FUNCTION` has a flags word.
    unsafe { set_word(result, NODE_FLAGS, word(result, NODE_FLAGS) | flags) };
    // The name may live in a temporary buffer, so the key is a copy.
    // SAFETY: a copy of UTF-8 bytes.
    let key = unsafe { crate::runtime::Buffer::join([name], b"").into_string() };
    put_member(registry, key, result, 0);
    if let Some(statuses) = error_statuses(name) {
        seed_error_prototype(result, key, statuses == DOM_EXCEPTIONS);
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
    install_parent(object, new_node(NULL));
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
    if prototype_value(parent) {
        install_parent(object, parent);
    }
}

fn install_parent(value: Json, parent: Json) -> bool {
    let target = storage(value);
    if target.is_null() {
        return false;
    }
    // SAFETY: `target` is the live property storage of `value`.
    unsafe { set_word(target, PROTOTYPE_OFFSET, address(parent)) };
    true
}

/// A subclass shares its prototype with the result of slice and subarray.
/// An intervening ordinary prototype need not be the constructor's prototype.
pub(in crate::json) fn inherit_typed_array_prototype(source: Json, result: Json) {
    let shared = builtin_prototype(Home::TypedArrayPrototype.name().as_bytes());
    let constructed = ancestors(source)
        .take_while(|&parent| parent != shared)
        .find(|&parent| {
            tag(parent) == OBJECT && tag(object_member(parent, b"constructor")) == FUNCTION
        });
    if let Some(parent) = constructed
        && ancestors(parent).any(|ancestor| ancestor == shared)
    {
        install_parent(result, parent);
    }
}

/// Whether the built-in constructor behind `callee` converts or rejects `argument` before it reads
/// the prototype of `new.target`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_reads_prototype_last(callee: Json, argument: Json) -> bool {
    let prototype = object_member(
        storage(reflection::std_json_function_target(callee)),
        b"prototype",
    );
    let argument = reflection::bound_arguments(callee)
        .and_then(|mut bound| bound.nth(1))
        .unwrap_or(argument);
    let builds = |names: &[&[u8]]| (names.iter()).any(|name| prototype == builtin_prototype(name));
    let typed_array = explicit_prototype(prototype) == Some(builtin_prototype(b"%TypedArray%"));
    builds(&[b"Number", b"String", b"Date", b"ArrayBuffer", b"DataView"])
        || typed_array && !is_object(argument)
        || builds(&[b"Promise", b"FinalizationRegistry"]) && tag(argument) != FUNCTION
        || builds(&[b"WeakRef"]) && crate::weak::identity(argument).is_none()
}

/// A top-level construction supplies its `new.target`. A call to `super` borrows
/// its receiver and leaves the outer constructor to finish the shared layout.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_construct_result(
    callee: Json,
    requested: Json,
    receiver: Json,
    result: Json,
) -> Json {
    let target = reflection::std_json_function_target(callee);
    if tag(requested) == FUNCTION {
        // SAFETY: construct_receiver checked both functions and began an ordinary object.
        unsafe {
            let archetype = object::finish(receiver);
            set_word(target, function::ARCHETYPE, address(archetype));
        }
    }
    if !reflection::std_json_is_builtin_constructor(target) {
        return if is_object(result) { result } else { receiver };
    }
    // A built-in returns the new object or the primitive the new object wraps.
    let result = reflection::std_json_to_object(result);
    if requested == callee || requested == target {
        return result;
    }
    // A derived Object ignores the argument, which may be someone else's object.
    if object_member(storage(target), b"prototype") == builtin_prototype(b"Object") {
        return receiver;
    }
    if let Some(parent) = explicit_prototype(receiver) {
        if storage(result).is_null() {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::FixedValue));
        }
        std_json_link_prototype(result, parent);
    }
    result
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

/// Inspecting the prototype of an error must not materialize its own properties.
pub(super) fn explicit_prototype(value: Json) -> Option<Json> {
    let properties = if tag(value) == EXCEPTION {
        // SAFETY: the view holds a live error, whose properties are null until first accessed.
        unsafe { (*pointer(value, 8).cast::<Exception>()).properties }
    } else {
        existing_storage(value)
    };
    let storage = NonNull::new(properties)?;
    NonNull::new(unsafe { pointer(storage.as_ptr(), PROTOTYPE_OFFSET) }).map(NonNull::as_ptr)
}

/// The prototype of `value` that no change replaced: its class's, and for an error its kind's.
pub(super) fn default_prototype(value: Json) -> Json {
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

/// Makes the new prototype `object` of the error class `name` hold what Node's holds before its
/// methods: a place for its constructor, which keeps its position once installed, and unless it
/// is `DOMException`'s, whose getters read each error, its `name` and empty `message`.
fn seed_error_prototype(object: Json, name: Json, dom: bool) {
    put_member(object, keys::CONSTRUCTOR.node(), object::hole(), 0);
    if !dom {
        put_member(object, keys::NAME.node(), name, 0);
        put_member(object, string_node(b"message"), string_node(b""), 0);
    }
}

pub(in crate::json) fn inherited_element(array: Json, index: u32) -> Json {
    if view::typed_array_length(array).is_some() {
        return null_mut();
    }
    let start = read::prototype(array);
    if read::nullish(tag(start)).is_some() {
        return null_mut();
    }
    let mut digits = [0; 66];
    read(
        start,
        Name::from_bytes(index_digits(index, &mut digits)),
        Read::Data,
    )
}

pub(in crate::json) fn ancestors(value: Json) -> impl Iterator<Item = Json> {
    core::iter::successors(NonNull::new(value), |p| {
        NonNull::new(read::prototype(p.as_ptr()))
    })
    .map(NonNull::as_ptr)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_has_prototype(value: Json, target: Json) -> bool {
    is_object(value) && ancestors(read::prototype(value)).any(|p| identity(p) == identity(target))
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_has_brand(value: Json, name: *mut u8) -> bool {
    !value.is_null() && brand(value) == unsafe { crate::runtime::bytes(name) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_instanceof(value: Json, name: *mut u8) -> bool {
    let name = unsafe { crate::runtime::bytes(name) };
    if REGISTRY.load(Relaxed).is_null() {
        return is_object(value)
            && ancestors(value)
                .last()
                .is_some_and(|root| is_object(root) && (name == b"Object" || brand(root) == name));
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
    NonNull::new(read::prototype(value)).map_or_else(|| new_node(NULL), NonNull::as_ptr)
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
    let current = read::prototype(value);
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
    if ancestors(parent).any(|p| identity(p) == identity(value)) {
        if throw {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Cyclic __proto__ value");
        }
        return false;
    }
    if !is_object(value) || install_parent(value, parent) {
        return true;
    }
    perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::FixedValue));
    false
}
