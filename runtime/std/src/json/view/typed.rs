use super::*;

pub(super) fn elements(origin: *mut u8, schema: u32) -> Option<Elements> {
    Some(Elements {
        raw: origin,
        kind: ElementKind::from_descriptor(schema)?,
    })
}

// These internal entry points stay out of line so the linker can specialize
// all callers, including indexed assignment and DefineOwnProperty.
#[inline(never)]
#[unsafe(export_name = "std_json_read_typed_element")]
pub(super) fn read_element(elements: Elements, index: u32) -> Option<NonNull<u8>> {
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
pub(crate) fn store_element(elements: Elements, index: u32, value: Json) -> Option<()> {
    if !elements.kind.bigint() {
        return store_number(elements, index, value);
    }
    let integer = unsafe { reflection::std_json_to_element_bigint(value).as_ref() }?;
    elements.set_bits(index, integer.bits());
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

pub(crate) fn typed_elements(value: Json) -> Option<Elements> {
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

/// # Safety
/// Both arguments are live and the buffer is the clone of the original owner.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_json_typed_array_on(
    value: Json,
    buffer: *mut perry_rt_sys::ByteBuffer,
) -> Json {
    let Some(elements) = typed_elements(value) else {
        return null_mut();
    };
    let origin = unsafe { elements.on_buffer(buffer) };
    if origin.is_null() {
        return null_mut();
    }
    native_view(address(origin), unsafe { word(value, 12) })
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
        elements.fill_bits(value.bits(), start, end);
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
