//! Native values crossing the JSON descriptor interpreter.
use perry_abi::layout::descriptor::{self as d, Absent, Codec};

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_boxed_word(head: u32, payload: u64) -> u64 {
    d::boxed_word(head, payload)
}

// A choice can run twice only under another choice.
#[repr(C)]
pub(crate) struct Checks {
    depth: u32,
    #[expect(
        clippy::box_collection,
        reason = "The decoder lends a single eight-byte result slot"
    )]
    memo: Option<alloc::boxed::Box<alloc::collections::BTreeMap<(u32, u32), u32>>>,
}

#[cfg(target_arch = "wasm32")]
const _: () = assert!(size_of::<Checks>() == size_of::<u64>());

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_json_known(checks: &mut Checks, schema: u32, value: u32) -> u32 {
    if let Some(&answer) = checks.memo.as_ref().and_then(|c| c.get(&(schema, value))) {
        return answer;
    }
    checks.depth += 1;
    u32::MAX
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_json_checked(
    checks: &mut Checks,
    schema: u32,
    value: u32,
    result: u32,
) -> u32 {
    if result == u32::MAX {
        return result;
    }
    checks.depth -= 1;
    if checks.depth != 0 {
        checks
            .memo
            .get_or_insert_default()
            .insert((schema, value), result);
    }
    result
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_json_finish(checks: &mut Checks) {
    checks.memo = None;
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_json_position(
    desc: *const u32,
    i: usize,
    length: usize,
    event: u32,
) -> u32 {
    use perry_abi::json::sequence::{Bounds, Event};
    let event = match event {
        0 => Event::Item,
        1 => Event::Hole,
        _ => Event::End,
    };
    // Only the extended descriptor has the prefix count and position table.
    unsafe {
        let fields = core::slice::from_raw_parts(desc.add(6), *desc.add(3) as usize);
        Bounds {
            required: *desc.add(4),
            rest: *desc.add(5),
        }
        .next(fields, i, length, event)
    }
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
        d::COPY_MISMATCH
    }
}
