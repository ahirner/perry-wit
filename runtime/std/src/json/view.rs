//! Lazy JSON views over native slots: values are read when a traversal visits them.
use super::*;
use crate::bytes::Elements;
use crate::runtime::{Buffer, bytes};
use crate::weak::Integrity;
use core::ptr::{NonNull, null_mut};
use perry_rt_sys::json::{ARRAY_PROTOTYPE, METADATA, NODE_FLAGS, keys};
use perry_rt_sys::layout::{ElementKind, array, descriptor as d, record, variant};

pub(super) mod collections;
mod wire;

fn read_slot(origin: *mut u8, offset: u32, schema: *mut u8) -> *mut u8 {
    let d::NativeValue { bits, tag } = unsafe {
        d::NativeValue::read(
            origin.add(offset as usize),
            d::header(address(schema)).1.elements(),
        )
    };
    reflection::box_slot(bits, tag, schema)
}

unsafe fn field_descriptor(schema: *mut u8, index: u32) -> *mut u8 {
    unsafe { schema.add((d::FIELDS + index * d::FIELD_SIZE) as usize) }
}

unsafe fn field_table(schema: *mut u8, count: u32) -> *const u32 {
    unsafe { pointer(schema, (d::FIELDS + count * d::FIELD_SIZE + 8) as usize).cast() }
}

unsafe fn slot_address(origin: *mut u8, schema: *mut u8, index: u32) -> *mut u8 {
    unsafe { origin.add(word(field_descriptor(schema, index), d::FIELD_OFFSET as usize) as usize) }
}

fn field(origin: *mut u8, schema: *mut u8, index: u32) -> *mut u8 {
    unsafe {
        let entry = field_descriptor(schema, index);
        read_slot(
            origin,
            word(entry, d::FIELD_OFFSET as usize),
            pointer(entry, d::FIELD_SCHEMA as usize),
        )
    }
}

/// The declared field of a record view named by the property key `key`.
pub(super) fn declared_field(value: Json, key: properties::Name<'_>) -> Option<u32> {
    unsafe {
        if tag(value) != VIEW || word(pointer(value, 12), 0) != d::RECORD {
            return None;
        }
        let bytes = key.bytes()?;
        let schema = pointer(value, 12);
        let count = word(schema, 4);
        let index = order::lookup_field(field_table(schema, count), count, bytes);
        (index < count).then_some(index)
    }
}

/// Store `value` in declared field `index` of a record view as compiled writes do, so compiled
/// reads see it. False when the field's representation cannot hold `value`.
pub(super) fn store_field(view: Json, index: u32, value: Json) -> bool {
    // SAFETY: a declared field of a live record view.
    unsafe {
        let entry = field_descriptor(pointer(view, 12), index);
        let at = slot_address(pointer(view, 8), pointer(view, 12), index);
        let schema = word(entry, d::FIELD_SCHEMA as usize);
        let Some((repr, bits)) = slot_bits(schema, value) else {
            return false;
        };
        bits.write(at, repr.elements());
    }
    true
}

/// The bits of `value` in a slot of the schema `desc` describes; none when the slot's
/// representation cannot hold `value`.
fn slot_bits(desc: u32, value: Json) -> Option<(d::Repr, d::NativeValue)> {
    let schema = node(desc & d::SCHEMA_MASK as u32);
    // SAFETY: a schema descriptor names a live schema node.
    let (kind, repr) = unsafe { d::header(desc) };
    let absent = d::Absent::from_json(tag(value));
    if repr == d::Repr::Numeric {
        let (tag, bits) = match absent {
            Some(missing) => (missing.tag(), 0),
            None => json_number(value)?.into_numeric(),
        };
        return Some((repr, d::NativeValue { tag, bits }));
    }
    let bits = match absent {
        Some(missing) if missing.allowed(desc) => missing.bits(repr).map(d::Sentinel::payload),
        Some(d::Absent::Omitted) if kind == d::JSON_VALUE => Some(0),
        _ if kind == d::JSON_VALUE_UNION => union_slot(schema, value),
        _ => word_bits(schema, value),
    };
    Some((repr, d::NativeValue::word(bits?)))
}

/// The single-word payload of a concrete native slot or value-union case.
fn word_bits(schema: *mut u8, value: Json) -> Option<u64> {
    let tag = tag(value);
    // SAFETY: the compiler supplies a live schema descriptor.
    match unsafe { word(schema, 0) } {
        d::NUMBER | d::SIGNED_INT | d::UNSIGNED_INT => {
            let number = json_number(value)?;
            // SAFETY: this is a numeric descriptor from the compiler.
            unsafe { d::header(address(schema)) }
                .1
                .number_word(number.projections())
        }
        d::BOOLEAN => (tag == BOOLEAN).then(|| u64::from(std_json_truthy(value))),
        d::STRING => (tag == STRING).then(|| u64::from(address(value))),
        d::JSON_VALUE => Some(u64::from(address(value))),
        _ => {
            let origin = std_json_native_origin(value, address(schema));
            (!origin.is_null()).then_some(u64::from(address(origin)))
        }
    }
}

/// A boxed reference can be reused only in its own native layout.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_native_origin(value: Json, schema: u32) -> *mut u8 {
    let schema = schema & d::SCHEMA_MASK as u32;
    // SAFETY: the decoder supplies a live descriptor. Both node kinds carry their owner at 8.
    unsafe {
        match tag(value) {
            VIEW if word(value, 12) & d::SCHEMA_MASK as u32 == schema => pointer(value, 8),
            BIGINT if word(node(schema), 0) == d::JSON_BIGINT => pointer(value, 8),
            _ => null_mut(),
        }
    }
}

/// Allocate a native object from a compiler-emitted, immutable pointer map.
unsafe fn allocate_native(size: u32, shape: *mut u8) -> *mut u8 {
    unsafe {
        let shape = shape.cast::<u32>();
        let layout = core::slice::from_raw_parts(shape, 2 + *shape.add(1) as usize);
        perry_rt_sys::alloc_zeroed(size, layout)
    }
}

/// Preserve a value's native identity when storing it in a closed union.
fn union_slot(schema: *mut u8, value: Json) -> Option<u64> {
    let name = string_bytes(std_json_type_of(value));
    unsafe {
        let count = word(schema, 4);
        for index in 0..count {
            let case = field_descriptor(schema, index);
            let tag = pointer(case, 0);
            if bytes(tag) != name {
                continue;
            }
            let bits = word_bits(pointer(case, 4), value)?;
            let layout = field_descriptor(schema, count);
            let origin = allocate_native(variant::RETAINED_SIZE, pointer(layout, 0));
            set_word(origin, variant::TAG as usize, address(tag));
            if word(case, 8) != 0 {
                set_word(origin, variant::OWNER as usize, bits as u32);
            }
            origin
                .add(variant::VALUE as usize)
                .cast::<u64>()
                .write(bits);
            return Some(u64::from(address(origin)));
        }
        None
    }
}

/// An array that a reflective write reaches: a JSON array, or the compiled array a view shows.
#[derive(Clone, Copy)]
pub(super) enum ArrayValue {
    Json(Json),
    Compiled {
        view: Json,
        origin: *mut u8,
        /// The element representation, as [array::Elements] encodes it.
        elements: u32,
        /// The schema descriptor of the elements.
        element: u32,
    },
}

impl ArrayValue {
    pub(super) fn of(value: Json) -> Option<Self> {
        if tag(value) == ARRAY {
            return Some(Self::Json(value));
        }
        let schema = native_schema(value, &[d::ARRAY])?;
        // SAFETY: an array view holds its origin, and its schema the element representation
        // and schema.
        unsafe {
            Some(Self::Compiled {
                view: value,
                origin: pointer(value, 8),
                elements: word(schema, 8),
                element: word(schema, 4),
            })
        }
    }

    /// The array as a value.
    pub(super) fn value(self) -> Json {
        match self {
            Self::Json(array) => array,
            Self::Compiled { view, .. } => view,
        }
    }

    pub(super) fn length(self) -> u32 {
        // SAFETY: a live JSON array or compiled array.
        unsafe {
            match self {
                Self::Json(array) => object::length(array),
                Self::Compiled { origin, .. } => word(origin, array::LEN as usize),
            }
        }
    }

    pub(super) fn dense_present(self, index: u32) -> bool {
        if index >= self.length() {
            return false;
        }
        // SAFETY: `index < self.length()` on a live JSON array or compiled array.
        unsafe {
            match self {
                Self::Json(array) => tag(data(object::element(array, index))) != ABSENT,
                Self::Compiled { origin, .. } => array_present(origin, index),
            }
        }
    }

    pub(super) fn hole(self, index: u32) {
        // SAFETY: a live JSON array or compiled array.
        unsafe {
            match self {
                Self::Json(array) => object::make_hole(array, index),
                Self::Compiled {
                    origin, elements, ..
                } => perry_rt_sys::array_hole(origin, index, elements),
            }
        }
    }

    /// Sets the length, as ArraySetLength does past its checks: a longer one adds holes.
    pub(super) fn set_length(self, length: u32) {
        // SAFETY: a live JSON array, or a live compiled array of the representation `elements`.
        unsafe {
            match self {
                Self::Json(array) => object::set_length(array, length),
                Self::Compiled {
                    origin, elements, ..
                } => match length.checked_sub(1) {
                    Some(last) if length > word(origin, array::LEN as usize) => {
                        perry_rt_sys::array_hole(origin, last, elements)
                    }
                    _ => set_word(origin, array::LEN as usize, length),
                },
            }
        }
    }

    /// Whether the dense buffer accepted the element. A distant index or incompatible
    /// compiled element can still be defined in the property object.
    pub(super) fn store_dense(self, index: u32, value: Json) -> bool {
        let (origin, elements, element) = match self {
            Self::Json(array) => {
                // SAFETY: a live ARRAY, an array index and an element node.
                return unsafe { object::store_element(array, index, element_value(value)) };
            }
            Self::Compiled {
                origin,
                elements,
                element,
                ..
            } => (origin, elements, element),
        };
        let Some((_, bits)) = slot_bits(element, value) else {
            return false;
        };
        // SAFETY: a live compiled array of the representation `elements`, which the hole
        // extends through `index`.
        unsafe {
            if index >= word(origin, array::LEN as usize) {
                perry_rt_sys::array_hole(origin, index, elements);
            }
            let elements = array::Elements::decode(elements);
            bits.write(
                pointer(origin, array::DATA as usize).add((index * elements.stride()) as usize),
                elements,
            );
            let holes = pointer(origin, array::HOLES as usize);
            if !holes.is_null() {
                *holes.add((index / 8) as usize) &= !(1 << (index % 8));
            }
        }
        true
    }
}

/// Element `index` of an array or tuple view, or `None` where it has none: an array hole, or past
/// the end of a tuple without extra elements.
fn indexed_slot(origin: *mut u8, schema: *mut u8, index: u32) -> Option<*mut u8> {
    unsafe {
        if word(schema, 0) == d::ARRAY {
            let stride = array::Elements::decode(word(schema, 8)).stride();
            let data = pointer(origin, array::DATA as usize);
            return array_present(origin, index)
                .then(|| read_slot(data, index * stride, pointer(schema, 4)));
        }
        if index < word(schema, 4) {
            return Some(field(origin, schema, index));
        }
        let graph = pointer(origin, record::JSON as usize);
        if graph.is_null() {
            return None;
        }
        index
            .checked_sub(word(graph, METADATA))
            .and_then(|i| own_array_element(graph, i))
    }
}

fn tuple_length(origin: *mut u8, schema: *mut u8) -> u32 {
    unsafe {
        let declared = word(schema, 4);
        let graph = pointer(origin, record::JSON as usize);
        if graph.is_null() {
            declared
        } else {
            declared.max(word(graph, METADATA) + word(graph, MEMBER_COUNT))
        }
    }
}

pub(super) fn array_length(value: Json) -> Option<u32> {
    unsafe {
        match tag(value) {
            ARRAY => Some(word(value, MEMBER_COUNT)),
            VIEW => {
                let (origin, schema) = (pointer(value, 8), pointer(value, 12));
                match word(schema, 0) {
                    d::ARRAY => Some(word(origin, array::LEN as usize)),
                    d::JSON_TUPLE => Some(tuple_length(origin, schema)),
                    _ => None,
                }
            }
            // An `OBJECT` node has a flags word.
            OBJECT if word(value, NODE_FLAGS) & ARRAY_PROTOTYPE != 0 => Some(0),
            _ => None,
        }
    }
}

const MAX_LENGTH: u64 = (1 << 53) - 1;

pub(super) fn to_length(value: Json, inherited: bool) -> Option<u64> {
    if let Some(len) = indexed_length(value) {
        return Some(u64::from(len));
    }
    let name = Name::from_bytes(b"length");
    let length = properties::read(value, name, Read::data(inherited));
    Some((json_to_number(length, inherited)? as u64).min(MAX_LENGTH))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_promise_origin(value: Json) -> *mut u8 {
    native_schema(value, &[d::JSON_PROMISE]).map_or(null_mut(), |_| unsafe { pointer(value, 8) })
}

/// Called after awaiting the native promise obtained from this view.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_promise_value(value: Json) -> Json {
    unsafe {
        let payload = pointer(pointer(value, 12), 4);
        let slot = pointer(value, 8).add(perry_rt_sys::layout::promise::VALUE as usize);
        let (_, repr) = d::header(address(payload));
        let slot = if repr == d::Repr::Numeric {
            pointer(slot, 0)
        } else {
            slot
        };
        read_slot(slot, 0, payload)
    }
}

/// The time value of a Date, which its built-in `valueOf` returns.
pub(super) fn date_time(value: Json) -> Option<f64> {
    native_schema(value, &[d::JSON_DATE]).map(|_| unsafe { pointer(value, 8).cast::<f64>().read() })
}

pub(super) fn native_schema(value: Json, kinds: &[u32]) -> Option<*mut u8> {
    unsafe {
        if tag(value) != VIEW {
            return None;
        }
        let schema = pointer(value, 12);
        kinds.contains(&word(schema, 0)).then_some(schema)
    }
}

#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_array_push(array: *mut u8, args: &array::Header) -> f64 {
    if !checked(array, Access::Read(Name::from_bytes(b"push"))) {
        return 0.0;
    }
    let schema = native_schema(array, &[d::ARRAY]);
    let Some(length) = to_length(array, true) else {
        return 0.0;
    };
    if length + u64::from(args.len) > MAX_LENGTH {
        perry_rt_sys::raise_static!(
            TYPE_ERROR,
            "Array-like length exceeds the maximum safe integer"
        );
        return 0.0;
    }
    // Only the compiled append bypasses ordinary property writes.
    if schema.is_some() {
        if !properties::array_length_writable(array) {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::AssignReadOnly));
            return 0.0;
        }
        if args.len > 0 && crate::weak::integrity(array) != Integrity::Extensible {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::AddProperty));
            return 0.0;
        }
    }
    let mut length = length as f64;
    unsafe {
        for item in super::arguments(args) {
            if let Some(schema) = schema {
                if json_array_append(pointer(array, 8), schema, item) != 0 {
                    perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid array element");
                    return length;
                }
            } else if properties::write_property(array, std_json_from_number(length), item, false)
                .is_none()
            {
                return length;
            }
            length += 1.0;
        }
        if schema.is_none() {
            properties::std_json_property_write(
                array,
                keys::LENGTH.node(),
                std_json_from_number(length),
                false,
            );
        }
    }
    length
}

#[inline(always)]
fn json_array_join(array: *mut u8, separator: *mut u8, inherited: bool) -> *mut u8 {
    if !checked(array, Access::Read(Name::from_bytes(b"join"))) {
        return null_mut();
    }
    let Some(length) = to_length(array, inherited) else {
        return null_mut();
    };
    let separator = if separator.is_null() {
        crate::runtime::from_static(perry_rt_sys::static_text!(","))
    } else {
        let text = reflection::json_display(separator, inherited);
        if text.is_null() {
            return text;
        }
        text
    };
    let mut text = perry_rt_sys::StringBuffer::default();
    for index in 0..length {
        if index > 0 {
            unsafe { text.append(separator) };
        }
        if !element_text(
            &mut text,
            json_index(array, index as f64, inherited),
            array,
            inherited,
        ) {
            return null_mut();
        }
    }
    text.into_string()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_array_join(array: *mut u8, separator: *mut u8) -> *mut u8 {
    json_array_join(array, separator, true)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_array_join_own(array: *mut u8, separator: *mut u8) -> *mut u8 {
    json_array_join(array, separator, false)
}

/// Raise the RangeError of a traversal deeper than its fixed stack, as Node raises one for a
/// structure deeper than its call stack.
pub(super) fn stack_exceeded() {
    perry_rt_sys::raise_static!(
        crate::runtime::RANGE_ERROR,
        "Maximum call stack size exceeded"
    );
}

/// Append ToString of `item`, an element of `outer` or `outer` itself, as Array.prototype.join
/// does: null and undefined append nothing, and an object converts with its built-in
/// `toString`. A nested array or byte view joins its elements with commas, on a stack as deep
/// as JSON nesting, and an array being joined, a cycle, appends nothing. False after a raise.
#[inline(always)]
pub(super) fn element_text(
    text: &mut perry_rt_sys::StringBuffer,
    item: Json,
    outer: Json,
    inherited: bool,
) -> bool {
    struct Open {
        array: Json,
        length: u32,
        next: u32,
    }
    let mut open = arrayvec::ArrayVec::<Open, { perry_rt_sys::json::MAX_DEPTH as usize }>::new();
    let mut item = item;
    loop {
        let joining = item == outer || open.iter().any(|entry| entry.array == item);
        if !matches!(tag(item), NULL | UNDEFINED | ABSENT) && !joining {
            if let Some(part) = reflection::primitive_text(item) {
                unsafe { text.append(part) };
            } else if let Some(length) = array_length(item).or_else(|| typed_array_length(item)) {
                let entry = Open {
                    array: item,
                    length,
                    next: 0,
                };
                if open.try_push(entry).is_err() {
                    stack_exceeded();
                    return false;
                }
            } else {
                let part = reflection::object_string(item, inherited);
                if part.is_null() {
                    return false;
                }
                unsafe { text.append(part) };
            }
        }
        loop {
            let Some(entry) = open.last_mut() else {
                return true;
            };
            if entry.next == entry.length {
                open.pop();
                continue;
            }
            if entry.next > 0 {
                text.push(',');
            }
            item = if inherited {
                element(entry.array, entry.next)
            } else {
                own_element(entry.array, entry.next).unwrap_or(null_mut())
            };
            entry.next += 1;
            break;
        }
    }
}

/// Own element `index` of an array, tuple or byte view, or `None` at a hole or past its length.
pub(super) fn own_element(value: Json, index: u32) -> Option<Json> {
    match tag(value) {
        ARRAY => return own_array_element(value, index),
        VIEW => {}
        _ => return None,
    }
    unsafe {
        let (origin, schema) = (pointer(value, 8), pointer(value, 12));
        if let Some(elements) = elements(origin, word(schema, 0)) {
            return read_element(elements, index).map(NonNull::as_ptr);
        }
        let len = array_length(value)?;
        if index >= len {
            return None;
        }
        indexed_slot(origin, schema, index).or_else(|| properties::stored_element(value, index))
    }
}

/// Element `index` of an array, tuple or byte view. Their elements are data properties, so the
/// read calls no getter; where an array has none, its prototype chain is read.
pub(super) fn element(value: Json, index: u32) -> Json {
    own_element(value, index).unwrap_or_else(|| properties::inherited_element(value, index))
}

fn elements(origin: *mut u8, schema: u32) -> Option<Elements> {
    Some(Elements {
        raw: origin,
        kind: ElementKind::from_descriptor(schema)?,
    })
}

// These internal entry points stay out of line so the linker can specialize
// all callers, including indexed assignment and DefineOwnProperty.
#[inline(never)]
#[unsafe(export_name = "std_json_read_typed_element")]
fn read_element(elements: Elements, index: u32) -> Option<NonNull<u8>> {
    if elements.kind.bigint() {
        let integer = elements.get_bigint(index)?;
        NonNull::new(scalar_node(BIGINT, address(integer.cast())))
    } else {
        read_number(elements, index)
    }
}

#[unsafe(export_name = "std_json_read_typed_element_number_views")]
fn read_number(elements: Elements, index: u32) -> Option<NonNull<u8>> {
    NonNull::new(std_json_from_number(elements.get(index)?))
}

#[unsafe(export_name = "std_json_read_typed_element_byte_views")]
fn read_byte(elements: Elements, index: u32) -> Option<NonNull<u8>> {
    read_number(Elements::bytes(elements.raw), index)
}

#[inline(never)]
#[unsafe(export_name = "std_json_write_typed_element")]
pub(super) fn store_element(elements: Elements, index: u32, value: Json) -> Option<()> {
    if !elements.kind.bigint() {
        return store_number(elements, index, value);
    }
    let integer = unsafe { reflection::std_json_to_element_bigint(value).as_ref() }?;
    elements.set_bits(index, crate::bytes::bigint_bits(integer));
    Some(())
}

#[unsafe(export_name = "std_json_write_typed_element_number_views")]
fn store_number(elements: Elements, index: u32, value: Json) -> Option<()> {
    elements.set(index, to_number(value)?);
    Some(())
}

#[unsafe(export_name = "std_json_write_typed_element_byte_views")]
fn store_byte(elements: Elements, index: u32, value: Json) -> Option<()> {
    store_number(Elements::bytes(elements.raw), index, value)
}

pub(super) fn typed_elements(value: Json) -> Option<Elements> {
    (tag(value) == VIEW)
        .then(|| unsafe { elements(pointer(value, 8), word(pointer(value, 12), 0)) })?
}

pub(crate) fn typed_array_length(value: Json) -> Option<u32> {
    typed_elements(value).map(Elements::length)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_typed_array(value: Json) -> bool {
    typed_elements(value).is_some()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_typed_array_length(value: Json) -> f64 {
    typed_array_length(value).map_or(-1.0, f64::from)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_typed_array_bytes(value: Json) -> *mut u8 {
    typed_elements(value).map_or(null_mut(), |elements| elements.raw)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_typed_array_checked_length(value: Json) -> f64 {
    typed_elements(value).map_or(-1.0, Elements::checked_length)
}

/// New views and copies keep the original element descriptor.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_typed_array_range(
    value: Json,
    start: f64,
    end: f64,
    copy_length: f64,
) -> Json {
    let Some(elements) = typed_elements(value) else {
        return null_mut();
    };
    let origin = elements.range(start, end, copy_length);
    if origin.is_null() {
        return null_mut();
    }
    let result = native_view(address(origin), unsafe { word(value, 12) });
    properties::inherit_typed_array_prototype(value, result);
    result
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_is_bigint_array(value: Json) -> bool {
    typed_elements(value).is_some_and(|elements| elements.kind.bigint())
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_typed_array_bigint_fill(
    receiver: Json,
    value: &perry_rt_sys::layout::Integer,
    start: f64,
    end: f64,
) {
    if let Some(elements) = typed_elements(receiver) {
        elements.fill_bits(crate::bytes::bigint_bits(value), start, end);
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_typed_array_fill(
    receiver: Json,
    value: f64,
    start: f64,
    end: f64,
) {
    if let Some(elements) = typed_elements(receiver) {
        elements.fill(value, start, end);
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_typed_array_set_from(receiver: Json, source: Json, offset: f64) {
    if let (Some(target), Some(source)) = (typed_elements(receiver), typed_elements(source)) {
        target.set_from(source, offset);
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_typed_array_join(
    value: Json,
    length: f64,
    separator: *mut u8,
) -> *mut u8 {
    typed_elements(value).map_or(null_mut(), |elements| {
        elements.join(length as u32, unsafe { bytes(separator) })
    })
}

#[unsafe(no_mangle)]
extern "C" fn std_json_typed_array_fill_byte_views(
    receiver: Json,
    value: f64,
    start: f64,
    end: f64,
) {
    if let Some(elements) = typed_elements(receiver) {
        crate::bytes::std_bytes_fill(elements.raw, value, start, end);
    }
}

#[unsafe(no_mangle)]
extern "C" fn std_json_typed_array_set_from_byte_views(receiver: Json, source: Json, offset: f64) {
    if let (Some(target), Some(source)) = (typed_elements(receiver), typed_elements(source)) {
        crate::bytes::std_bytes_set_from(target.raw, source.raw, offset);
    }
}

#[unsafe(no_mangle)]
extern "C" fn std_json_typed_array_join_byte_views(
    value: Json,
    length: f64,
    separator: *mut u8,
) -> *mut u8 {
    typed_elements(value).map_or(null_mut(), |elements| unsafe {
        crate::bytes::std_bytes_join(elements.raw, length, separator)
    })
}

pub(super) fn indexed_length(value: Json) -> Option<u32> {
    array_length(value)
        .or_else(|| typed_array_length(value))
        .or_else(|| (tag(value) == STRING).then(|| scalars_length(string_bytes(value))))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iteration_bound(value: Json, array_like: bool) -> f64 {
    if let Some(n) = indexed_length(value) {
        return if array_like { f64::from(n) } else { -1.0 };
    }
    if native_schema(value, &[d::JSON_MAP, d::JSON_SET]).is_some()
        || reflection::iterator_kind(value).is_some()
    {
        return -1.0;
    }
    match nullish(value) {
        None if array_like => return to_length(value, true).unwrap_or_default() as f64,
        // `Array.from` reads the iterator method of a nullish value first.
        Some(_) if array_like => raise_not_iterable(value),
        _ => perry_rt_sys::raise_static!(TYPE_ERROR, "value is not iterable"),
    }
    0.0
}

use perry_rt_sys::collections::{IteratorMethod, IteratorView};

pub(super) fn iterator_kind(value: Json) -> Option<IteratorView> {
    native_iterator(value).map(|(kind, _)| kind)
}

pub(super) fn pair(first: Json, second: Json) -> Json {
    snapshot(ARRAY, [first, second].into_iter().map(|v| (v, null_mut())))
}

fn native_iterator(value: Json) -> Option<(IteratorView, *mut u8)> {
    if tag(value) != VIEW {
        return None;
    }
    unsafe {
        let schema = pointer(value, 12);
        Some((IteratorView::from_descriptor(word(schema, 0))?, schema))
    }
}

/// A live, native array cursor that escaped through a boxed reference.
pub(super) struct ArrayCursor {
    method: IteratorMethod,
    origin: *mut u8,
    schema: *mut u8,
    index: *mut f64,
}

impl ArrayCursor {
    pub(super) fn of(view: Json) -> Option<Self> {
        let (IteratorView::Array(method), schema) = native_iterator(view)? else {
            return None;
        };
        unsafe {
            let origin = pointer(view, 8);
            Some(Self {
                method,
                origin,
                schema,
                index: slot_address(origin, schema, 0).cast(),
            })
        }
    }

    pub(super) fn source(&self) -> Json {
        if unsafe { self.index.read() }.is_infinite() {
            return null_mut();
        }
        field(self.origin, self.schema, 1)
    }

    pub(super) fn advance(&self, len: f64) -> f64 {
        unsafe {
            let index = self.index.read();
            if index >= len {
                self.index.write(f64::INFINITY);
                return -1.0;
            }
            self.index.write(index + 1.0);
            self.method.position(index)
        }
    }
}

/// Return the yielded position, or infinity on exhaustion. Collection positions use insertion
/// sequence numbers so compaction between steps preserves a live iterator's place.
#[inline(always)]
fn json_iterator_next(value: Json, from: f64, output: *mut u8, bound: f64, inherited: bool) -> f64 {
    unsafe {
        let length = (bound >= 0.0)
            .then_some(bound)
            .or_else(|| indexed_length(value).map(f64::from));
        let item = if let Some(length) = length {
            (from < length).then(|| (from, json_index(value, from, inherited)))
        } else if let Some(kind) = reflection::iterator_kind(value) {
            reflection::yielded(value, kind).map(|v| (from, v))
        } else {
            collections::next(value, from, None).map(|(_, seq, item)| (seq, item))
        };
        item.map_or(f64::INFINITY, |(position, value)| {
            set_word(pointer(output, array::DATA as usize), 0, address(value));
            position
        })
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iterator_next(
    value: Json,
    from: f64,
    output: *mut u8,
    bound: f64,
) -> f64 {
    json_iterator_next(value, from, output, bound, true)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iterator_next_own(
    value: Json,
    from: f64,
    output: *mut u8,
    bound: f64,
) -> f64 {
    json_iterator_next(value, from, output, bound, false)
}

pub(super) fn variant_case(origin: *mut u8, schema: *mut u8) -> Option<*mut u8> {
    unsafe {
        let tag = bytes(pointer(origin, variant::TAG as usize));
        (0..word(schema, 4)).find_map(|index| {
            let case = field_descriptor(schema, index);
            (bytes(pointer(case, 0)) == tag).then_some(case)
        })
    }
}

fn is_result(schema: Json, count: u32) -> bool {
    // SAFETY: every variant descriptor ends with its storage and label metadata.
    unsafe { word(field_descriptor(schema, count), 12) != 0 }
}

unsafe fn variant_keys(schema: Json, case: Json) -> (Json, Json) {
    unsafe {
        if is_result(schema, word(schema, 4)) {
            let success = bytes(pointer(case, 0)) == b"ok";
            (
                keys::OK.node(),
                if success {
                    keys::VALUE.node()
                } else {
                    keys::ERROR.node()
                },
            )
        } else {
            (keys::TAG.node(), keys::VAL.node())
        }
    }
}

fn variant_graph(origin: *mut u8, schema: *mut u8) -> *mut u8 {
    unsafe {
        let metadata = field_descriptor(schema, word(schema, 4));
        if word(metadata, 8) == 0 {
            null_mut()
        } else {
            pointer(origin, variant::JSON as usize)
        }
    }
}

/// The property graph shared by all views of a native object.
pub(super) unsafe fn storage<const CREATE: bool>(value: Json) -> *mut u8 {
    unsafe {
        let (origin, schema) = (pointer(value, 8), pointer(value, 12));
        match word(schema, 0) {
            d::RECORD => {
                let graph = pointer(origin, record::JSON as usize);
                if !graph.is_null() || !CREATE {
                    return graph;
                }
                let count = word(schema, 4);
                let graph = order::order_graph(origin, field_table(schema, count), count);
                set_word(origin, record::JSON as usize, address(graph));
                graph
            }
            code if code == d::JSON_DATA_VIEW || ElementKind::from_descriptor(code).is_some() => {
                // SAFETY: a byte view or DataView origin is a live `Bytes`.
                let view = &mut *origin.cast::<perry_rt_sys::Bytes>();
                if view.properties.is_null() && CREATE {
                    view.properties = new_node(OBJECT);
                }
                view.properties
            }
            d::JSON_DICTIONARY | d::JSON_VARIANT | d::JSON_TUPLE | d::JSON_PROMISE => null_mut(),
            _ => crate::weak::properties::<CREATE>(value),
        }
    }
}

pub(super) fn property(value: Json, name: &[u8]) -> Option<*mut u8> {
    unsafe {
        let (origin, schema) = (pointer(value, 8), pointer(value, 12));
        let count = word(schema, 4);
        match word(schema, 0) {
            d::RECORD => {
                let index = order::lookup_field(field_table(schema, count), count, name);
                (index < count && order::field_present(origin, count, index, name))
                    .then(|| field(origin, schema, index))
            }
            d::ARRAY | d::JSON_TUPLE if name == b"length" => {
                Some(std_json_from_number(f64::from(array_length(value)?)))
            }
            code if matches!(code, d::ARRAY | d::JSON_TUPLE)
                || ElementKind::from_descriptor(code).is_some() =>
            {
                own_element(value, array_index(name)?)
            }
            d::JSON_DICTIONARY => {
                let schema = node(count);
                let data = pointer(origin, array::DATA as usize);
                (0..word(origin, array::LEN as usize)).rev().find_map(|i| {
                    let entry = pointer(data, i as usize * 8);
                    let key = reflection::std_json_display_plain(field(entry, schema, 0));
                    (bytes(key) == name).then(|| field(entry, schema, 1))
                })
            }
            d::JSON_VARIANT => {
                let case = variant_case(origin, schema)?;
                let (key, payload) = variant_keys(schema, case);
                match name {
                    b"ok" if key == keys::OK.node() => Some(perry_rt_sys::json::object::boolean(
                        payload == keys::VALUE.node(),
                    )),
                    b"tag" if key == keys::TAG.node() => Some(pointer(case, 0)),
                    k if k == bytes(payload) && word(case, 4) != 0 => {
                        Some(read_slot(origin, variant::VALUE, pointer(case, 4)))
                    }
                    // The decoder retains the input graph, including superseded payloads.
                    _ => member_entry(variant_graph(origin, schema), name)
                        .filter(|entry| tag(entry.data()) != ABSENT)
                        .map(Entry::value),
                }
            }
            _ => None,
        }
    }
}

unsafe fn dictionary_graph(origin: *mut u8, schema: *mut u8, values: bool) -> Json {
    unsafe {
        let data = pointer(origin, array::DATA as usize);
        snapshot(
            OBJECT,
            (0..word(origin, array::LEN as usize)).map(|i| {
                let row = pointer(data, i as usize * 8);
                let key = reflection::std_json_display_plain(field(row, schema, 0));
                let value = if values {
                    field(row, schema, 1)
                } else {
                    null_mut()
                };
                (value, key)
            }),
        )
    }
}

pub(super) unsafe fn key_graph(value: Json) -> *mut u8 {
    unsafe {
        let (origin, schema) = (pointer(value, 8), pointer(value, 12));
        let count = word(schema, 4);
        match word(schema, 0) {
            d::RECORD => order::order_graph(origin, field_table(schema, count), count),
            d::JSON_DICTIONARY => dictionary_graph(origin, node(count), false),
            d::JSON_VARIANT => {
                let Some(case) = variant_case(origin, schema) else {
                    return null_mut();
                };
                let graph = new_node(OBJECT);
                let (key, payload) = variant_keys(schema, case);
                append(graph, null_mut(), key);
                if word(case, 4) != 0 {
                    append(graph, null_mut(), payload);
                }
                let extra = variant_graph(origin, schema);
                for (member, entry) in members(extra) {
                    let key = perry_rt_sys::json::object::key(extra, member);
                    properties::put_member(graph, key, entry.data(), entry.attributes);
                }
                graph
            }
            _ => storage::<false>(value),
        }
    }
}

pub(super) fn array_present(origin: *mut u8, index: u32) -> bool {
    unsafe { !array::is_hole(pointer(origin, array::HOLES as usize), index) }
}

/// Truncate sparse override entries in `graph` above `length`, stopping above the highest
/// non-configurable element (or any present element when `level >= Sealed`).
fn kept_length_with(
    graph: Json,
    level: Integrity,
    current: u32,
    length: u32,
    present: impl Fn(u32) -> bool,
    delete_sparse: bool,
) -> u32 {
    if level < Integrity::Sealed && graph.is_null() {
        return length;
    }
    let mut i = current;
    while i > length {
        i -= 1;
        if !graph.is_null() {
            let mut buf = [0u8; 10];
            let name = Name::from_bytes(properties::index_bytes(i, &mut buf));
            if let Some(member) = properties::own(graph, name) {
                let flags = unsafe { object::attributes(graph, member) };
                if level >= Integrity::Sealed || flags & member::PERMANENT != 0 {
                    return i + 1;
                }
                if delete_sparse {
                    unsafe { object::remove(graph, member) };
                }
                continue;
            }
        }
        if level >= Integrity::Sealed && present(i) {
            return i + 1;
        }
    }
    length
}

/// Throw when the integrity level or per-element/length descriptors of the compiled `array`
/// refuse a method's shortening of it to `length`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_check_truncate(array: *mut u8, length: u32) {
    let graph = crate::weak::graph(array);
    let level = crate::weak::closed(array);
    // SAFETY: a live compiled array.
    let current = unsafe { word(array, array::LEN as usize) };
    if kept_length_with(
        graph,
        level,
        current,
        length,
        |index| array_present(array, index),
        false,
    ) != length
    {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DeleteProperty));
    } else if !properties::graph_length_writable(graph, level) && length < current {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::AssignReadOnly));
    }
}

/// The array length `number` converts to; None after Node's RangeError for another number.
pub(super) fn valid_length(number: f64) -> Option<u32> {
    let length = number as u32;
    if f64::from(length) != number {
        perry_rt_sys::raise_static!(crate::runtime::RANGE_ERROR, "Invalid array length");
        return None;
    }
    Some(length)
}

/// `array.length = length` of a compiled array: checks read-only `length`, shortens down to any
/// non-configurable element, then raises on failure and returns the length compiled code extends
/// it to with holes.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_array_set_length(
    array: *mut u8,
    length: f64,
    references: bool,
) -> f64 {
    let graph = crate::weak::graph(array);
    let level = crate::weak::closed(array);
    // SAFETY: a live compiled array.
    let current = unsafe { word(array, array::LEN as usize) };
    if !properties::graph_length_writable(graph, level) {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::AssignReadOnly));
        return f64::from(current);
    }
    let Some(length) = valid_length(length) else {
        return 0.0;
    };
    if length < current {
        let kept = kept_length_with(
            graph,
            level,
            current,
            length,
            |index| array_present(array, index),
            true,
        );
        // The collector traces the whole backing allocation, including slots past the new length.
        // SAFETY: reference slots are eight bytes wide and the removed range was live.
        unsafe {
            if references && kept < current {
                let data = pointer(array, array::DATA as usize).cast::<u64>();
                core::ptr::write_bytes(data.add(kept as usize), 0, (current - kept) as usize);
            }
            set_word(array, array::LEN as usize, kept);
        }
        if kept != length {
            perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DeleteProperty));
        }
    }
    f64::from(length)
}

#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "__perry_helper")]
unsafe extern "C" {
    fn json_array_append(array: *mut u8, schema: *mut u8, value: Json) -> u32;
}

pub(super) fn to_json(value: Json) -> Json {
    #[cfg(target_arch = "wasm32")]
    if native_schema(value, &[d::JSON_DATE]).is_some() {
        return unsafe {
            crate::date::iso(pointer(value, 8).cast()).unwrap_or_else(|| new_node(NULL))
        };
    }
    value
}

fn snapshot(kind: u32, members: impl Iterator<Item = (*mut u8, *mut u8)>) -> *mut u8 {
    let graph = new_node(kind);
    for (item, key) in members {
        append(graph, item, key);
    }
    graph
}

/// A dense numeric buffer can be streamed directly without allocating a graph per element.
/// Inlined into each serializer instantiation, so a module that links one pays no call.
#[inline(always)]
pub(super) fn write_numeric_array(text: &mut Buffer, value: Json) -> bool {
    let Some(schema) = native_schema(value, &[d::ARRAY]) else {
        return false;
    };
    unsafe {
        let element = pointer(schema, 4);
        if address(element) & d::ABSENCE_MASK != 0 || word(element, 0) != d::NUMBER {
            return false;
        }
        let array = &*pointer(value, 8).cast::<array::Header>();
        text.push(b'[');
        for i in 0..array.len {
            if i > 0 {
                text.push(b',');
            }
            if array_present(pointer(value, 8), i) {
                let n = f64::from_bits(*array.data.add(i as usize));
                writer::append_number(text, Number::Float(n));
            } else {
                text.extend_from_slice(b"null");
            }
        }
        text.push(b']');
    }
    true
}

/// Materialize one level, preserving holes, field presence and property order.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_snapshot(value: Json) -> *mut u8 {
    if tag(value) != VIEW {
        return value;
    }
    unsafe {
        let (origin, schema) = (pointer(value, 8), pointer(value, 12));
        if word(schema, 0) == d::JSON_DICTIONARY {
            return dictionary_graph(origin, pointer(schema, 4), true);
        }
        if let Some(length) = array_length(value) {
            let graph = properties::existing_storage(value);
            return snapshot(
                ARRAY,
                (0..length).map(|i| {
                    let item = indexed_slot(origin, schema, i)
                        .or_else(|| {
                            if graph.is_null() {
                                return None;
                            }
                            let mut buf = [0u8; 10];
                            let name = Name::from_bytes(properties::index_bytes(i, &mut buf));
                            properties::own(graph, name).map(|m| Entry::member(graph, m).value())
                        })
                        .unwrap_or_else(object::hole);
                    (item, null_mut())
                }),
            );
        }

        snapshot(
            OBJECT,
            own_keys(value, Keys::Enumerable)
                .values()
                .map(|name| (properties::read(value, Name::of(name), Read::Own), name)),
        )
    }
}
