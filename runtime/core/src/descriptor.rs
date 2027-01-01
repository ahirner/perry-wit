//! Native values crossing the JSON descriptor interpreter.
use perry_abi::json::sequence::Event;
use perry_abi::layout::descriptor::{self as d, Absent, Codec};

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_boxed_word(head: u32, payload: u64) -> u64 {
    d::boxed_word(head, payload)
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_json_position(
    desc: *const u32,
    i: usize,
    length: usize,
    event: Event,
) -> u32 {
    let (bounds, fields) = unsafe { d::sequence_fields(desc) };
    bounds.next(fields, i, length, event)
}

/// # Safety
/// The name table has `count` rows. The key has `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn perry_json_lookup(
    table: *const u32,
    count: u32,
    data: *const u8,
    len: usize,
) -> u32 {
    let key = unsafe { core::slice::from_raw_parts(data, len) };
    unsafe { d::field_index(table, count, |name| perry_abi::json::key_cmp(key, name)) }
}

/// # Safety
/// The schema and tag are live. Case names are unique and sorted by UTF-8 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn perry_json_case(schema: *mut u8, name: *mut u8) -> *const [u32; 3] {
    use crate::string::bytes;
    unsafe {
        let cases = core::slice::from_raw_parts(
            schema.add(d::FIELDS as usize).cast::<[u32; 3]>(),
            *schema.cast::<u32>().add(1) as usize,
        );
        let tag = bytes(name);
        d::named(cases, |key| tag.cmp(bytes(key as *mut u8))).map_or(core::ptr::null(), |row| row)
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_json_field(schema: u32, index: u32) -> u32 {
    schema + d::row_offset(index)
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_json_required(schema: u32) -> u32 {
    unsafe { d::count_input(0, schema) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_absent_bits(schema: u32, absent: u32) -> u64 {
    let (_, repr) = unsafe { d::header(schema) };
    match Absent::from_offset(absent.into()).and_then(|a| a.bits(repr)) {
        Some(sentinel) => sentinel.payload(),
        None => panic!("invalid native absence"),
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_field_present(schema: u32, at: *const u64) -> bool {
    let (_, repr) = unsafe { d::header(schema) };
    let bits = repr.normalize(unsafe { *at });
    !Absent::reads_undefined(repr.absence(bits, schema))
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_copy_value(
    schema: u32,
    plan: *const u32,
    bits: u64,
    position: i32,
) -> i32 {
    // A native decoder consumes this result before it descends into a child.
    let out = unsafe { *plan } as *mut u64;
    let source = unsafe { *plan.add(1) };
    let (_, repr) = unsafe { d::header(source) };
    let value = match position {
        d::COPY_ROOT => Some(bits),
        d::COPY_ELEMENT if bits == 0 => None,
        d::COPY_ELEMENT | d::COPY_FIELD => Some(unsafe { *(bits as *const u64) }),
        _ => return d::TYPE_MISMATCH,
    }
    .map(|bits| repr.normalize(bits));
    let absent = if let Some(bits) = value {
        unsafe { out.write(bits) };
        repr.absence(bits, source)
    } else {
        Some(Absent::Omitted)
    };
    let (target, target_repr) = unsafe { d::header(schema) };
    let missing = match absent {
        Some(a) => a.serialized(position),
        None => match Codec::of(target) {
            Codec::Number => {
                let Some(number) = value.and_then(|bits| repr.number(bits)) else {
                    return d::TYPE_MISMATCH;
                };
                if let Some(bits) = d::json_float(number.to_bits()) {
                    unsafe { out.write(bits) };
                    return 0;
                }
                Some(Absent::Null)
            }
            Codec::Signed | Codec::Unsigned | Codec::Boolean | Codec::String => return 0,
            Codec::Aggregate => return d::COPY_CHILDREN,
            Codec::Value | Codec::Opaque | Codec::Empty => return d::TYPE_MISMATCH,
        },
    };
    if let Some(missing) = missing
        && missing.allowed(schema)
        && let Some(sentinel) = missing.bits(target_repr)
    {
        unsafe { out.write(sentinel.payload()) };
        0
    } else {
        d::SCHEMA_FAILURE
    }
}
