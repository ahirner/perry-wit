//! Native values crossing the JSON descriptor interpreter.
use perry_abi::layout::descriptor::{self as d, Absent, Codec, NativeValue};

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_store_slot(schema: u32, at: *mut u8, bits: u64, tag: i32) {
    unsafe { NativeValue { bits, tag }.write(at, d::header(schema).1.elements()) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_absent_bits(schema: u32, tag: i32) -> u64 {
    let (_, repr) = unsafe { d::header(schema) };
    match Absent::from_tag(tag).and_then(|a| a.bits(repr)) {
        Some(sentinel) => sentinel.payload(),
        None => panic!("invalid native absence"),
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_field_present(schema: u32, at: *const u8) -> bool {
    let (_, repr) = unsafe { d::header(schema) };
    let value = unsafe { NativeValue::read(at, repr.elements()) }.normalized(repr);
    !matches!(
        value.absence(repr, schema),
        Some(Absent::Undefined | Absent::Omitted)
    )
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_copy_value(
    schema: u32,
    plan: *const u32,
    bits: u64,
    tag: i32,
    position: i32,
) -> i32 {
    // A native decoder consumes this result before it descends into a child.
    let out = unsafe { *plan } as *mut NativeValue;
    let source = unsafe { *plan.add(1) };
    let (_, repr) = unsafe { d::header(source) };
    let value = match position {
        d::COPY_ROOT => Some(NativeValue { bits, tag }),
        d::COPY_ELEMENT if bits == 0 => None,
        d::COPY_ELEMENT | d::COPY_FIELD => {
            Some(unsafe { NativeValue::read(bits as *const u8, repr.elements()) })
        }
        _ => return d::TYPE_MISMATCH,
    }
    .map(|v| v.normalized(repr));
    let absent = if let Some(value) = value {
        unsafe { out.write(value) };
        value.absence(repr, source)
    } else {
        Some(Absent::Null)
    };
    let (target, target_repr) = unsafe { d::header(schema) };
    let mut failure = d::COPY_ABSENT;
    let missing = match absent {
        Some(Absent::Undefined | Absent::Omitted) => {
            if schema & d::UNDEFINED_ALLOWED != 0 {
                failure = d::COPY_UNDEFINED;
            }
            if position == d::COPY_FIELD {
                Absent::Omitted
            } else if position == d::COPY_ELEMENT {
                Absent::Null
            } else {
                return failure;
            }
        }
        Some(Absent::Null) => Absent::Null,
        None => match Codec::of(target) {
            Codec::Number => {
                let Some(number) = value.and_then(|v| v.number(repr)) else {
                    return d::TYPE_MISMATCH;
                };
                let number = number.as_f64();
                if number.is_finite() {
                    unsafe { out.write(NativeValue::word((number + 0.0).to_bits())) };
                    return 0;
                }
                failure = d::COPY_NONFINITE;
                Absent::Null
            }
            Codec::Signed | Codec::Unsigned | Codec::Boolean | Codec::String => return 0,
            Codec::Aggregate => return d::COPY_CHILDREN,
            Codec::Value | Codec::Opaque | Codec::Empty => return d::TYPE_MISMATCH,
        },
    };
    if missing.allowed(schema)
        && let Some(sentinel) = missing.bits(target_repr)
    {
        unsafe {
            out.write(NativeValue {
                bits: sentinel.payload(),
                tag: missing.tag(),
            })
        };
        0
    } else {
        failure
    }
}
