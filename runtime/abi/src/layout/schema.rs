use super::{native::Repr, numeric::Integer};
use crate::json::{Absent, sequence};
use core::cmp::Ordering;

pub const LAST_KIND: u32 = JSON_CHOICE;

#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Codec {
    Number,
    Signed,
    Unsigned,
    Boolean,
    String,
    Value,
    Aggregate,
    Empty,
    Opaque,
}

macro_rules! descriptors {
    ($width:ident; $($kind:ident = $code:literal => $codec:ident $(, $repr:expr)?;)+) => {
        $(#[cfg_attr(verus_keep_ghost, verus_spec)] pub const $kind: u32 = $code;)+

        impl Codec {
            #[inline(always)]
            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns Self::of(kind)))]
            pub const fn of(kind: u32) -> Self {
                match kind {
                    $($kind => Self::$codec,)+
                    _ => Self::Opaque,
                }
            }
        }

        impl Repr {
            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns Self::storage(kind, $width)))]
            pub fn storage(kind: u32, $width: u32) -> Option<Self> {
                match kind {
                    $($($kind => Some($repr),)?)+
                    _ => match (kind, Integer::new($width, kind == SIGNED_INT)) {
                        (SIGNED_INT | UNSIGNED_INT, Some(domain)) => Some(Self::Integer(domain)),
                        _ => None,
                    },
                }
            }
        }
    };
}

descriptors! {
    width;
    NUMBER = 1 => Number, Self::F64;
    BOOLEAN = 2 => Boolean, Self::Bool;
    STRING = 3 => String, Self::Ref;
    RECORD = 4 => Aggregate, Self::Ref;
    ARRAY = 5 => Aggregate, Self::Ref;
    EXCEPTION = 6 => Opaque, Self::Ref;
    SIGNED_INT = 8 => Signed;
    UNSIGNED_INT = 9 => Unsigned;
    JSON_VALUE = 10 => Value, Self::Ref;
    JSON_TUPLE = 12 => Aggregate, Self::Ref;
    JSON_VARIANT = 13 => Aggregate, Self::Ref;
    JSON_DICTIONARY = 15 => Aggregate, Self::Ref;
    JSON_DATE = 16 => Opaque, Self::Ref;
    JSON_BIGINT = 17 => Opaque, Self::Ref;
    JSON_VALUE_UNION = 18 => Aggregate, Self::VALUE_UNION;
    JSON_MAP = 19 => Opaque, Self::Ref;
    JSON_SET = 20 => Opaque, Self::Ref;
    JSON_BYTES = 21 => Opaque, Self::Ref;
    JSON_BUFFER = 22 => Opaque, Self::Ref;
    JSON_DATA_VIEW = 23 => Opaque, Self::Ref;
    JSON_REGEX = 24 => Opaque, Self::Ref;
    JSON_OPAQUE = 25 => Opaque, Self::Ref;
    JSON_WEAK_COLLECTION = 34 => Opaque, Self::Ref;
    JSON_INT32_ARRAY = 35 => Opaque, Self::Ref;
    JSON_PROMISE = 36 => Opaque, Self::Ref;
    JSON_READ_RESULT = 37 => Opaque, Self::Ref;
    JSON_NEVER = 38 => Empty, sequence::empty_repr(width);
    JSON_UINT8_CLAMPED_ARRAY = 39 => Opaque, Self::Ref;
    JSON_INT8_ARRAY = 40 => Opaque, Self::Ref;
    JSON_UINT16_ARRAY = 41 => Opaque, Self::Ref;
    JSON_INT16_ARRAY = 42 => Opaque, Self::Ref;
    JSON_UINT32_ARRAY = 43 => Opaque, Self::Ref;
    JSON_FLOAT16_ARRAY = 44 => Opaque, Self::Ref;
    JSON_FLOAT32_ARRAY = 45 => Opaque, Self::Ref;
    JSON_FLOAT64_ARRAY = 46 => Opaque, Self::Ref;
    JSON_BIGINT64_ARRAY = 47 => Opaque, Self::Ref;
    JSON_BIGUINT64_ARRAY = 48 => Opaque, Self::Ref;
    JSON_CHOICE = 49 => Aggregate, Self::Ref;
}

pub const UNDEFINED_ALLOWED: u32 = 1;
pub const NULL_ALLOWED: u32 = 2;
pub const ABSENCE_MASK: u32 = UNDEFINED_ALLOWED | NULL_ALLOWED;
pub const SCHEMA_MASK: u32 = !ABSENCE_MASK;
pub const FIELDS: u32 = 8;
pub const FIELD_SIZE: u32 = 12;
pub const FIELD_SCHEMA: u32 = 4;
pub const FIELD_OFFSET: u32 = 8;

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns reference(base, undefined, null)))]
pub fn reference(base: u32, undefined: bool, null: bool) -> u32 {
    let u = if undefined { UNDEFINED_ALLOWED } else { 0 };
    let n = if null { NULL_ALLOWED } else { 0 };
    u | n | base
}

impl Absent {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open), verus_spec(returns self.allowed(descriptor)))]
    pub fn allowed(self, descriptor: u32) -> bool {
        let flag = match self {
            Self::Null => NULL_ALLOWED,
            Self::Undefined | Self::Omitted => UNDEFINED_ALLOWED,
        };
        descriptor & flag != 0
    }
}

/// Bare JSON accepts omission. A field validated before boxing still
/// has its own absence contract.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires count < u32::MAX,
    ensures out == count + if necessary(schema,header) {1int} else {0int}))]
pub fn count_required(count: u32, schema: u32, header: [u32; 2]) -> u32 {
    let [kind, detail] = header;
    if Absent::Undefined.allowed(schema)
        || kind == JSON_VALUE && detail == 0 && !Absent::Null.allowed(schema)
    {
        count
    } else {
        count + 1
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns row(name, child, offset)))]
pub fn row(name: u32, child: u32, offset: u32) -> [u32; 3] {
    [name, child, offset]
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns prefix(array, width, bounds)))]
pub fn prefix(array: [u32; 3], width: u32, bounds: sequence::Bounds) -> [u32; 6] {
    let [kind, item, repr] = array;
    [kind, item, repr, width, bounds.required, bounds.rest]
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns positions(header)))]
pub fn positions(header: &[u32; 6]) -> (u32, sequence::Bounds) {
    let [_, _, _, width, required, rest] = *header;
    (width, sequence::Bounds { required, rest })
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 8 + 12 * index <= u32::MAX,
    ensures out == 4 * (2 + 3 * index)))]
pub fn row_offset(index: u32) -> u32 {
    FIELDS + index * FIELD_SIZE
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures Repr::storage(out.0, out.1) == Some(Repr::Integer(domain)),
        out.1 == domain.bits(), out.0 == if domain.limits().lower < 0 { SIGNED_INT } else { UNSIGNED_INT }))]
pub fn integer(domain: Integer) -> (u32, u32) {
    (
        if domain.signed() {
            SIGNED_INT
        } else {
            UNSIGNED_INT
        },
        domain.bits(),
    )
}

/// Both tables are sorted. Fields compare length before bytes, cases compare tag text.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires searchable(rows@, compare),
    ensures out matches Some(e) ==> exists |i:int| #[trigger] hit(rows@,compare,i) && *e == rows@[i],
        forall |i:int| #[trigger] hit(rows@,compare,i) ==> (out matches Some(e) && *e == rows@[i])))]
pub fn named<const N: usize>(
    rows: &[[u32; N]],
    compare: impl Fn(u32) -> Ordering,
) -> Option<&[u32; N]> {
    if rows.len() < 16 {
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant
            it.index@ <= 15, forall |i:int| #[trigger] hit(rows@,compare,i) ==> it.index@ <= i))]
        for row in rows {
            if matches!(compare(row[0]), Ordering::Equal) {
                #[cfg(verus_keep_ghost)]
                proof! { assert(hit(rows@,compare,it.index@ as int)); }
                return Some(row);
            }
        }
        return None;
    }
    let (mut lo, mut hi) = (0, rows.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant
        lo <= hi <= rows.len(),
        forall |i:int| #[trigger] hit(rows@,compare,i) ==> lo <= i < hi,
        decreases hi-lo))]
    while lo < hi {
        let width = hi - lo;
        let i = lo + width / 2;
        let row = &rows[i];
        match compare(row[0]) {
            Ordering::Equal => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(hit(rows@,compare,i as int)); }
                return Some(row);
            }
            Ordering::Less => hi = i,
            Ordering::Greater => lo = i + 1,
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(hi-lo <= width/2); }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires searchable(names@,compare), names.len() <= u32::MAX,
        forall |i:int| 0 <= i < names.len() ==> (#[trigger] names@[i])[1] < names.len(),
    ensures out <= names.len(), out == names.len() <==> (forall |i:int| !#[trigger] hit(names@,compare,i)),
        forall |i:int| #[trigger] hit(names@,compare,i) ==> out == names@[i][1]))]
pub fn slot(names: &[[u32; 2]], compare: impl Fn(u32) -> Ordering) -> u32 {
    match named(names, compare) {
        Some(entry) => entry[1],
        None => names.len() as u32,
    }
}
