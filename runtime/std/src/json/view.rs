//! Lazy JSON views over native slots: values are read when a traversal visits them.
use super::*;
use crate::runtime::{Buffer, bytes};
use core::ptr::null_mut;
use perry_rt_sys::json::{METADATA, keys};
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
    use perry_rt_sys::layout::numeric::Tag;
    unsafe {
        let entry = field_descriptor(pointer(view, 12), index);
        let at = pointer(view, 8).add(word(entry, d::FIELD_OFFSET as usize) as usize);
        let desc = word(entry, d::FIELD_SCHEMA as usize);
        let schema = node(desc & d::SCHEMA_MASK as u32);
        let kind = word(schema, 0);
        if kind == d::JSON_NUMERIC {
            let Some((tag, bits)) = (match tag(value) {
                NULL => Some((Tag::Null as i32, 0)),
                UNDEFINED => Some((Tag::Undefined as i32, 0)),
                _ => json_number(value).map(Number::into_numeric),
            }) else {
                return false;
            };
            at.cast::<i32>().write(tag);
            at.add(8).cast::<u64>().write(bits);
            return true;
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
                d::JSON_BIGINT => (tag == BIGINT).then(|| u64::from(word(value, 8))),
                _ => (tag == VIEW && word(value, 12) & d::SCHEMA_MASK as u32 == address(schema))
                    .then(|| u64::from(word(value, 8))),
            },
        };
        bits.map(|bits| at.cast::<u64>().write(bits)).is_some()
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
    if !checked(array) || crate::weak::is_frozen(array) {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Cannot append to array");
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
    if !checked(array) {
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
    if tag(value) == ARRAY {
        return own_array_element(value, index);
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

pub(super) fn bytes_length(value: Json) -> Option<u32> {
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
    if array_like && checked(value) {
        to_length(value) as f64
    } else {
        perry_rt_sys::raise_static!(TYPE_ERROR, "value is not iterable");
        0.0
    }
}

/// Next live entry of a boxed `Map` or `Set` at or after insertion sequence `from`.
pub(super) fn collection_next(value: Json, from: f64) -> Option<(f64, Json)> {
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
            .skip(start)
            .copied()
            .find(|&entry| word(node(entry as u32), live) != 0)
            .map(|entry| {
                let key = field(node(entry as u32), schema, 0);
                let item = if map {
                    let val = field(node(entry as u32), schema, 1);
                    snapshot(ARRAY, [key, val].into_iter().map(|v| (v, null_mut())))
                } else {
                    key
                };
                (seq(entry), item)
            })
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
            collection_next(value, from)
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

#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "__perry_helper")]
unsafe extern "C" {
    fn json_array_append(array: *mut u8, schema: *mut u8, value: Json) -> u32;
    fn time_date_iso(ms: f64, out: *mut u8, capacity: u32) -> u64;
}

/// Both Date.prototype.toISOString and JSON serialization use the UTC formatter.
#[cfg(target_arch = "wasm32")]
fn date_text(date: *const f64) -> Option<*mut u8> {
    let mut text = [0; 32];
    let result = unsafe { time_date_iso(*date, text.as_mut_ptr(), text.len() as u32) };
    (result >> 32 == 0).then(|| crate::runtime::from_bytes(&text[..result as u32 as usize]))
}

#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_date_json(date: *const f64) -> *mut u8 {
    date_text(date).unwrap_or_default()
}

#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_date_iso(date: *const f64) -> *mut u8 {
    date_text(date).unwrap_or_else(|| {
        perry_rt_sys::raise_static!(crate::runtime::RANGE_ERROR, "Invalid time value");
        null_mut()
    })
}

pub(super) fn to_json(value: Json) -> Json {
    #[cfg(target_arch = "wasm32")]
    if native_schema(value, &[d::JSON_DATE]).is_some() {
        return unsafe { date_text(pointer(value, 8).cast()).unwrap_or_else(|| new_node(NULL)) };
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
