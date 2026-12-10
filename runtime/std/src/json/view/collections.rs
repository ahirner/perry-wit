//! Boxed access to native Map and Set storage and their live cursors.
use super::*;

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
pub(in crate::json) fn next(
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

/// A boxed reference to a native collection cursor shares its position and exhaustion.
pub(in crate::json) fn advance_cursor(view: Json) -> Option<Option<Json>> {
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
        let item = next(source, seq, Some(kind));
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
