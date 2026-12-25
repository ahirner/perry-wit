//! The length and the number-keyed properties of compiled arrays.
use super::*;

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

/// The array length `number` converts to; None after a RangeError for another number or one above
/// `longest`.
pub(crate) fn valid_length(number: f64, longest: u32) -> Option<u32> {
    let length = number as u32;
    if f64::from(length) != number || length > longest {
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
    let Some(length) = valid_length(length, array::dense_lengths().upper as u32) else {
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

fn number_property(array: *mut u8, key: f64) -> Option<Json> {
    let mut text = [0; 40];
    let name = Name::from_bytes(crate::runtime::number_format(key, &mut text));
    properties::stored_value(crate::weak::graph(array), name)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_array_copy_properties(copy: *mut u8, source: *mut u8) {
    let source = crate::weak::graph(source);
    if !source.is_null() {
        super::std_json_spread_properties(crate::weak::native_properties::<true>(copy), source);
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_array_has_property(array: *mut u8, key: f64) -> bool {
    number_property(array, key).is_some()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_array_get_property(array: *mut u8, key: f64, schema: u32) -> u64 {
    let value = number_property(array, key).unwrap_or(null_mut());
    slot_bits(schema, value).unwrap_or_else(|| unreachable!("a property outside its element type"))
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_array_set_property(
    array: *mut u8,
    key: f64,
    bits: u64,
    schema: *mut u8,
) {
    if perry_rt_sys::json::numeric_index(key).is_some() {
        perry_rt_sys::raise_static!(crate::runtime::RANGE_ERROR, "Invalid array index");
        return;
    }
    let name = crate::number::text(key);
    let value = reflection::box_slot(bits, schema);
    properties::set_stored(crate::weak::native_properties::<true>(array), name, value);
}
