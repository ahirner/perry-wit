//! Lazy JSON views over native slots: values are read when a traversal visits them.
use super::*;
use crate::runtime::{Buffer, bytes};
use crate::weak::Integrity;
use core::ptr::null_mut;
use perry_rt_sys::json::{ARRAY_PROTOTYPE, METADATA, NODE_FLAGS, keys};
use perry_rt_sys::layout::{array, descriptor as d, record, variant};

fn read_slot(origin: *mut u8, offset: u32, schema: *mut u8) -> *mut u8 {
    let (bits, tag) = unsafe {
        let at = origin.add(offset as usize);
        let numeric = word(node(address(schema) & d::SCHEMA_MASK as u32), 0) == d::JSON_NUMERIC;
        if numeric {
            (*at.add(8).cast::<u64>(), word(at, 0) as i32)
        } else {
            (*at.cast::<u64>(), 0)
        }
    };
    reflection::box_slot(bits, tag, schema)
}

unsafe fn field_descriptor(schema: *mut u8, index: u32) -> *mut u8 {
    unsafe { schema.add((d::FIELDS + index * d::FIELD_SIZE) as usize) }
}

unsafe fn field_table(schema: *mut u8, count: u32) -> *const u32 {
    unsafe { pointer(schema, (d::FIELDS + count * d::FIELD_SIZE + 8) as usize).cast() }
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
pub(super) fn declared_field(value: Json, key: Json) -> Option<u32> {
    unsafe {
        if tag(value) != VIEW || word(pointer(value, 12), 0) != d::RECORD {
            return None;
        }
        let Key::String(bytes) = properties::Name::of(key).key() else {
            return None;
        };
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
        let at = pointer(view, 8).add(word(entry, d::FIELD_OFFSET as usize) as usize);
        let Some(bits) = slot_bits(word(entry, d::FIELD_SCHEMA as usize), value) else {
            return false;
        };
        bits.write(at);
    }
    true
}

/// What a native slot holds for a value, as compiled writes store it.
enum SlotBits {
    /// A numeric tag and its payload.
    Numeric(i32, u64),
    Word(u64),
}

impl SlotBits {
    /// # Safety
    /// `at` is a live slot of the representation these bits are for.
    unsafe fn write(self, at: *mut u8) {
        unsafe {
            match self {
                Self::Numeric(tag, bits) => {
                    at.cast::<i32>().write(tag);
                    at.add(8).cast::<u64>().write(bits);
                }
                Self::Word(bits) => at.cast::<u64>().write(bits),
            }
        }
    }
}

/// The bits of `value` in a slot of the schema `desc` describes; none when the slot's
/// representation cannot hold `value`.
fn slot_bits(desc: u32, value: Json) -> Option<SlotBits> {
    use perry_rt_sys::layout::numeric::Tag;
    let schema = node(desc & d::SCHEMA_MASK as u32);
    // SAFETY: a schema descriptor names a live schema node.
    let kind = unsafe { word(schema, 0) };
    if kind == d::JSON_NUMERIC {
        let (tag, bits) = match tag(value) {
            NULL => (Tag::Null as i32, 0),
            UNDEFINED => (Tag::Undefined as i32, 0),
            _ => json_number(value)?.into_numeric(),
        };
        return Some(SlotBits::Numeric(tag, bits));
    }
    let base = match kind {
        d::NUMBER => d::UNDEFINED_BITS,
        d::BOOLEAN => d::UNDEFINED_BOOL as u64,
        _ => 0,
    };
    let bits = match tag(value) {
        UNDEFINED if desc & d::UNDEFINED_ALLOWED != 0 => Some(base),
        NULL if desc & d::NULL_ALLOWED != 0 => Some(base + 1),
        tag => match kind {
            d::NUMBER => json_number(value).map(|number| number.as_f64().to_bits()),
            d::BOOLEAN => (tag == BOOLEAN).then(|| u64::from(std_json_truthy(value))),
            d::STRING => (tag == STRING).then(|| u64::from(address(value))),
            d::JSON_VALUE => Some(u64::from(address(value))),
            d::JSON_VALUE_UNION => union_slot(schema, value),
            // SAFETY: a BigInt node holds its value's address.
            d::JSON_BIGINT => (tag == BIGINT).then(|| u64::from(unsafe { word(value, 8) })),
            // SAFETY: a view holds its origin and schema.
            _ => unsafe {
                (tag == VIEW && word(value, 12) & d::SCHEMA_MASK as u32 == address(schema))
                    .then(|| u64::from(word(value, 8)))
            },
        },
    };
    bits.map(SlotBits::Word)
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
            let SlotBits::Word(bits) = slot_bits(word(case, 4), value)? else {
                return None;
            };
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

    /// Stores `value` as element `index` of a compiled array, as a compiled write does, after
    /// holes that extend the array to it. False when its elements cannot hold `value`.
    pub(super) fn store_compiled(self, index: u32, value: Json) -> bool {
        let Self::Compiled {
            origin,
            elements,
            element,
            ..
        } = self
        else {
            return false;
        };
        let Some(bits) = slot_bits(element, value) else {
            return false;
        };
        // SAFETY: a live compiled array of the representation `elements`, which the hole
        // extends through `index`.
        unsafe {
            if index >= word(origin, array::LEN as usize) {
                perry_rt_sys::array_hole(origin, index, elements);
            }
            let stride = array::Elements::decode(elements).stride();
            bits.write(pointer(origin, array::DATA as usize).add((index * stride) as usize));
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

#[inline(always)]
fn to_length_with(value: Json, inherited: bool) -> u64 {
    indexed_length(value).map(u64::from).unwrap_or_else(|| {
        let name = Key::String(b"length").into();
        let length = if inherited {
            properties::read(value, name, false)
        } else {
            properties::read_own(value, name)
        };
        let n = json_to_number(length, inherited);
        (n as u64).min((1 << 53) - 1)
    })
}

pub(super) fn to_length(value: Json) -> u64 {
    to_length_with(value, true)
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
    if !checked(array, Access::Read(Key::String(b"push").into())) {
        return 0.0;
    }
    // Without items, push only sets the length, which only freezing fixes.
    let level = crate::weak::integrity(array);
    if args.len == 0 && level == Integrity::Frozen {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::AssignReadOnly));
        return 0.0;
    }
    if args.len > 0 && level != Integrity::Extensible {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::AddProperty));
        return 0.0;
    }
    let schema = native_schema(array, &[d::ARRAY]);
    let mut length = to_length(array) as f64;
    unsafe {
        for &item in core::slice::from_raw_parts(args.data, args.len as usize) {
            let item = node(item as u32);
            if let Some(schema) = schema {
                if json_array_append(pointer(array, 8), schema, item) != 0 {
                    perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid array element");
                    return length;
                }
            } else if word(array, 0) == ARRAY {
                append(array, item, null_mut());
            } else {
                properties::std_json_property_write(
                    array,
                    std_json_from_number(length),
                    item,
                    false,
                );
            }
            length += 1.0;
        }
        if schema.is_none() && word(array, 0) != ARRAY {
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
    if !checked(array, Access::Read(Key::String(b"join").into())) {
        return null_mut();
    }
    let separator = if separator.is_null() {
        b",".as_slice()
    } else {
        let text = reflection::json_display(separator, inherited);
        if text.is_null() {
            return text;
        }
        unsafe { bytes(text) }
    };
    let mut text = Buffer::new();
    for index in 0..to_length_with(array, inherited) {
        if index > 0 {
            text.extend_from_slice(separator);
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
    unsafe { text.into_string() }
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
pub(super) fn element_text(text: &mut Buffer, item: Json, outer: Json, inherited: bool) -> bool {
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
                text.extend_from_slice(unsafe { bytes(part) });
            } else if let Some(length) = array_length(item).or_else(|| bytes_length(item)) {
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
                text.extend_from_slice(unsafe { bytes(part) });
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
                text.push(b',');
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
        if word(schema, 0) == d::JSON_BYTES {
            let len = crate::bytes::std_bytes_length(origin) as u32;
            return (index < len).then(|| {
                let bits = crate::bytes::std_bytes_get(origin, f64::from(index));
                std_json_from_number(f64::from_bits(bits))
            });
        }
        let len = array_length(value)?;
        (index < len)
            .then(|| indexed_slot(origin, schema, index))
            .flatten()
    }
}

/// Element `index` of an array, tuple or byte view. Their elements are data properties, so the
/// read calls no getter; where an array has none, its prototype chain is read.
pub(super) fn element(value: Json, index: u32) -> Json {
    own_element(value, index).unwrap_or_else(|| properties::inherited_element(value, index))
}

pub(crate) fn bytes_length(value: Json) -> Option<u32> {
    native_schema(value, &[d::JSON_BYTES])?;
    Some(crate::bytes::std_bytes_length(unsafe { pointer(value, 8) }) as u32)
}

pub(super) fn indexed_length(value: Json) -> Option<u32> {
    array_length(value)
        .or_else(|| bytes_length(value))
        .or_else(|| (tag(value) == STRING).then(|| scalars_length(string_bytes(value))))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_json_iteration_bound(value: Json, array_like: bool) -> f64 {
    if indexed_length(value).is_some()
        || native_schema(value, &[d::JSON_MAP, d::JSON_SET]).is_some()
    {
        return -1.0;
    }
    match nullish(value) {
        None if array_like => return to_length(value) as f64,
        // `Array.from` reads the iterator method of a nullish value first.
        Some(_) if array_like => raise_not_iterable(value),
        _ => perry_rt_sys::raise_static!(TYPE_ERROR, "value is not iterable"),
    }
    0.0
}

/// A storage slot of the native collection box, independent of its public properties.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_collection_slot(value: Json, index: f64) -> Json {
    let Some(schema) = native_schema(value, &[d::JSON_MAP, d::JSON_SET]) else {
        return null_mut();
    };
    unsafe {
        let index = index as u32;
        if index >= word(schema, 4) {
            return null_mut();
        }
        field(pointer(value, 8), schema, index)
    }
}

/// Write an internal collection slot using its compiled storage representation.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_set_collection_slot(receiver: Json, index: f64, value: Json) {
    if let Some(schema) = native_schema(receiver, &[d::JSON_MAP, d::JSON_SET, d::JSON_TUPLE])
        && (index as u32) < unsafe { word(schema, 4) }
        && store_field(receiver, index as u32, value)
    {
        return;
    }
    perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid collection storage slot");
}

/// Allocate a storage tuple using the native layout of the collection's entries.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_new_collection_entry(
    collection: Json,
    key: Json,
    value: Json,
    sequence: f64,
) -> Json {
    let Some(schema) = native_schema(collection, &[d::JSON_MAP, d::JSON_SET]) else {
        return null_mut();
    };
    unsafe {
        let map = word(schema, 0) == d::JSON_MAP;
        let entries = pointer(field_descriptor(schema, 0), d::FIELD_SCHEMA as usize);
        let schema = pointer(entries, 4);
        let count = word(schema, 4);
        let layout = field_descriptor(schema, count);
        let origin = allocate_native(word(layout, 0), pointer(layout, 4));
        let order = (0..count).fold(0, perry_rt_sys::json::append_field);
        set_word(origin, record::ORDER as usize, order);
        let entry = scalar_node(VIEW, address(origin));
        set_word(entry, 12, address(schema));
        if !store_field(entry, 0, key) || (map && !store_field(entry, 1, value)) {
            perry_rt_sys::raise_static!(TYPE_ERROR, "Value does not fit collection storage");
            return null_mut();
        }
        slot_address(origin, schema, count - 2)
            .cast::<u64>()
            .write(1);
        slot_address(origin, schema, count - 1)
            .cast::<f64>()
            .write(sequence);
        entry
    }
}

/// Drop the payload and clear the live flag, retaining the insertion sequence for cursors.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_retire_collection_entry(entry: Json) {
    let Some(schema) = native_schema(entry, &[d::JSON_TUPLE]) else {
        return;
    };
    unsafe {
        let origin = pointer(entry, 8);
        let count = word(schema, 4);
        let start = slot_address(origin, schema, 0);
        let sequence = slot_address(origin, schema, count - 1);
        start.write_bytes(0, sequence.offset_from(start) as usize);
    }
}

/// Next live entry of a boxed `Map` or `Set` at or after insertion sequence `from`.
pub(super) fn collection_next(
    value: Json,
    from: f64,
    projection: Option<u32>,
) -> Option<(usize, f64, Json)> {
    unsafe {
        let schema = native_schema(value, &[d::JSON_MAP, d::JSON_SET])?;
        let map = word(schema, 0) == d::JSON_MAP;
        let entries = field_descriptor(schema, 0);
        let array = pointer(
            pointer(value, 8),
            word(entries, d::FIELD_OFFSET as usize) as usize,
        );
        let schema = pointer(pointer(entries, d::FIELD_SCHEMA as usize), 4);
        if word(array, array::LEN as usize) == 0 {
            return None;
        }
        let entries = core::slice::from_raw_parts(
            pointer(array, array::DATA as usize).cast::<u64>(),
            word(array, array::LEN as usize) as usize,
        );
        let offset = |i| word(field_descriptor(schema, i), d::FIELD_OFFSET as usize) as usize;
        let sequence = offset(if map { 3 } else { 2 });
        let live = offset(if map { 2 } else { 1 });
        let seq = |entry: u64| *node(entry as u32).add(sequence).cast::<f64>();
        let start = entries.partition_point(|&entry| seq(entry) < from);
        entries
            .iter()
            .copied()
            .enumerate()
            .skip(start)
            .find(|&(_, entry)| word(node(entry as u32), live) != 0)
            .map(|(index, entry)| {
                let key = field(node(entry as u32), schema, 0);
                let value = || {
                    if map {
                        field(node(entry as u32), schema, 1)
                    } else {
                        key
                    }
                };
                let item = match projection.unwrap_or(if map { 2 } else { 0 }) {
                    0 => value(),
                    1 => key,
                    _ => snapshot(ARRAY, [key, value()].into_iter().map(|v| (v, null_mut()))),
                };
                (index, seq(entry), item)
            })
    }
}

/// A live, native array cursor that escaped through a boxed reference.
pub(super) struct ArrayCursor {
    origin: *mut u8,
    schema: *mut u8,
    index: *mut f64,
}

unsafe fn slot_address(origin: *mut u8, schema: *mut u8, index: u32) -> *mut u8 {
    unsafe { origin.add(word(field_descriptor(schema, index), d::FIELD_OFFSET as usize) as usize) }
}

impl ArrayCursor {
    pub(super) fn of(view: Json) -> Option<Self> {
        let schema = native_schema(
            view,
            &[
                d::JSON_ARRAY_KEYS,
                d::JSON_ARRAY_VALUES,
                d::JSON_ARRAY_ENTRIES,
            ],
        )?;
        unsafe {
            let origin = pointer(view, 8);
            Some(Self {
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
            index * 4.0 + f64::from(word(self.schema, 0) - d::JSON_ARRAY_VALUES)
        }
    }
}

/// A boxed reference to a native collection cursor shares its position and exhaustion.
pub(super) fn advance_collection_cursor(view: Json) -> Option<Option<Json>> {
    let schema = native_schema(
        view,
        &[
            d::JSON_COLLECTION_KEYS,
            d::JSON_COLLECTION_VALUES,
            d::JSON_COLLECTION_ENTRIES,
        ],
    )?;
    unsafe {
        let origin = pointer(view, 8);
        let source = field(origin, schema, 0);
        let cursor = field(origin, schema, 1);
        let cursor_origin = pointer(cursor, 8);
        let cursor_schema = pointer(cursor, 12);
        let position = |slot| slot_address(cursor_origin, cursor_schema, slot).cast::<f64>();
        let seq = position(1).read();
        let kind = word(schema, 0) - d::JSON_COLLECTION_VALUES;
        let item = collection_next(source, seq, Some(kind));
        if let Some((index, seq, item)) = item {
            position(0).write(index as f64 + 1.0);
            position(1).write(seq + 1.0);
            position(2).write(
                slot_address(pointer(source, 8), pointer(source, 12), 3)
                    .cast::<f64>()
                    .read(),
            );
            Some(Some(item))
        } else {
            position(0).write(f64::INFINITY);
            position(1).write(f64::INFINITY);
            Some(None)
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
        } else {
            collection_next(value, from, None).map(|(_, seq, item)| (seq, item))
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

/// The property storage of a view: a record's ordered graph, or a byte view's own properties.
pub(super) unsafe fn storage(value: Json, create: bool) -> *mut u8 {
    unsafe {
        let (origin, schema) = (pointer(value, 8), pointer(value, 12));
        match word(schema, 0) {
            d::RECORD => {
                let graph = pointer(origin, record::JSON as usize);
                if !graph.is_null() || !create {
                    return graph;
                }
                let count = word(schema, 4);
                let graph = order::order_graph(origin, field_table(schema, count), count);
                set_word(origin, record::JSON as usize, address(graph));
                graph
            }
            d::JSON_BYTES | d::JSON_DATA_VIEW => {
                // SAFETY: a byte view or DataView origin is a live `Bytes`.
                let view = &mut *origin.cast::<perry_rt_sys::Bytes>();
                if view.properties.is_null() && create {
                    view.properties = new_node(OBJECT);
                }
                view.properties
            }
            _ => null_mut(),
        }
    }
}

pub(super) fn property(value: Json, name: &[u8]) -> Option<*mut u8> {
    unsafe {
        let (origin, schema) = (pointer(value, 8), pointer(value, 12));
        let count = word(schema, 4);
        // Records, byte views and variants keep their other properties in a member graph.
        let graph = match word(schema, 0) {
            d::RECORD => {
                let index = order::lookup_field(field_table(schema, count), count, name);
                if index < count {
                    return order::field_present(origin, count, index, name)
                        .then(|| field(origin, schema, index));
                }
                pointer(origin, record::JSON as usize)
            }
            d::JSON_BYTES => {
                if let Some(i) = array_index(name) {
                    return (f64::from(i) < crate::bytes::std_bytes_length(origin)).then(|| {
                        std_json_from_number(f64::from_bits(crate::bytes::std_bytes_get(
                            origin,
                            f64::from(i),
                        )))
                    });
                }
                // SAFETY: a byte view's origin is a live `Bytes`.
                (*origin.cast::<perry_rt_sys::Bytes>()).properties
            }
            d::JSON_DATA_VIEW => {
                // SAFETY: a DataView's origin is a live `Bytes`.
                (*origin.cast::<perry_rt_sys::Bytes>()).properties
            }
            d::ARRAY | d::JSON_TUPLE => {
                let length = array_length(value)?;
                if name == b"length" {
                    return Some(std_json_from_number(f64::from(length)));
                }
                return indexed_slot(origin, schema, array_index(name).filter(|&i| i < length)?);
            }
            d::JSON_DICTIONARY => {
                let schema = node(count);
                let data = pointer(origin, array::DATA as usize);
                return (0..word(origin, array::LEN as usize)).rev().find_map(|i| {
                    let entry = pointer(data, i as usize * 8);
                    let key = reflection::std_json_display_plain(field(entry, schema, 0));
                    (bytes(key) == name).then(|| field(entry, schema, 1))
                });
            }
            d::JSON_VARIANT => {
                let case = variant_case(origin, schema)?;
                match name {
                    b"tag" => return Some(pointer(case, 0)),
                    b"val" if word(case, 4) != 0 => {
                        return Some(read_slot(origin, variant::VALUE, pointer(case, 4)));
                    }
                    _ => variant_graph(origin, schema),
                }
            }
            _ => return None,
        };
        member_entry(graph, name)
            .filter(|entry| tag(entry.data()) != ABSENT)
            .map(Entry::value)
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
            // SAFETY: a byte view or DataView origin is a live `Bytes`.
            d::JSON_BYTES | d::JSON_DATA_VIEW => (*origin.cast::<perry_rt_sys::Bytes>()).properties,
            d::JSON_DICTIONARY => dictionary_graph(origin, node(count), false),
            d::JSON_VARIANT => {
                let Some(case) = variant_case(origin, schema) else {
                    return null_mut();
                };
                let graph = new_node(OBJECT);
                append(graph, null_mut(), keys::TAG.node());
                if word(case, 4) != 0 {
                    append(graph, null_mut(), keys::VAL.node());
                }
                let extra = variant_graph(origin, schema);
                for (member, entry) in members(extra) {
                    let key = perry_rt_sys::json::object::key(extra, member);
                    properties::put_member(graph, key, entry.data(), entry.attributes);
                }
                graph
            }
            _ => null_mut(),
        }
    }
}

pub(super) fn array_present(origin: *mut u8, index: u32) -> bool {
    unsafe { !array::is_hole(pointer(origin, array::HOLES as usize), index) }
}

/// Throw when the integrity level of the compiled `array` refuses a method's shortening of it to
/// `length`, as Node words the first refused step: deleting an element it holds there, which a
/// sealed array refuses, or else setting `length`, which a frozen one refuses.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_check_truncate(array: *mut u8, length: u32) {
    let level = crate::weak::closed(array);
    // SAFETY: a live compiled array.
    let current = unsafe { word(array, array::LEN as usize) };
    if kept_length(level, current, length, |index| array_present(array, index)) != length {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::DeleteProperty));
    } else if level == Integrity::Frozen && length < current {
        perry_rt_sys::raise(TYPE_ERROR, messages::text(Message::AssignReadOnly));
    }
}

/// The length ArraySetLength leaves an array of `current` elements at integrity `level` when it
/// sets `length`: a sealed array deletes elements from the end only down to the last one it
/// holds (`present`), so a result above `length` means the change failed.
pub(super) fn kept_length(
    level: Integrity,
    current: u32,
    length: u32,
    present: impl Fn(u32) -> bool,
) -> u32 {
    if level < Integrity::Sealed {
        return length;
    }
    (length..current)
        .rev()
        .find(|&index| present(index))
        .map_or(length, |index| index + 1)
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

/// `array.length = length` of a compiled array past its frozen check: shortens the array, then
/// raises where a sealed one keeps an element, and returns the length compiled code extends it
/// to with holes.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_array_set_length(array: *mut u8, length: f64) -> f64 {
    let Some(length) = valid_length(length) else {
        return 0.0;
    };
    // SAFETY: a live compiled array.
    let current = unsafe { word(array, array::LEN as usize) };
    if length < current {
        let level = crate::weak::closed(array);
        let kept = kept_length(level, current, length, |index| array_present(array, index));
        // SAFETY: a shorter length of a live compiled array.
        unsafe { set_word(array, array::LEN as usize, kept) };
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
            return snapshot(
                ARRAY,
                (0..length).map(|i| {
                    let item = indexed_slot(origin, schema, i).unwrap_or_else(object::hole);
                    (item, null_mut())
                }),
            );
        }

        snapshot(
            OBJECT,
            own_keys(value, Keys::Enumerable).values().map(|name| {
                let Some(item) = property(value, bytes(name)) else {
                    panic!("an own key without a value");
                };
                (item, name)
            }),
        )
    }
}
