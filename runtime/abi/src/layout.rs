//! Wasm32 aggregate layouts shared by generated code and runtime artifacts.
#[macro_use]
#[path = "layout/time.rs"]
pub mod time;

pub mod record {
    pub const PACKED_FIELDS: usize = 8;
    pub const ORDER: u32 = 0;
    pub const JSON: u32 = 4;
    pub const HEADER: u32 = 8;
    pub const SLOT: u32 = super::array::SLOT;

    pub const fn field(index: usize) -> u32 {
        HEADER + SLOT * index as u32
    }
}

macro_rules! elements {
    ($($kind:ident => $descriptor:ident, $family:literal, $width:literal;)*) => {
        /// The low two bits encode log2(bytes per element). Each numeric
        /// family has at most one representation of a given width.
        #[repr(u8)]
        #[derive(Clone, Copy, PartialEq, Eq)]
        pub enum ElementKind { $($kind = ($family << 2) | u8::ilog2($width) as u8,)* }

        impl ElementKind {
            #[inline(never)]
            pub const fn from_descriptor(code: u32) -> Option<Self> {
                match code {
                    $(descriptor::$descriptor => Some(Self::$kind),)*
                    _ => None,
                }
            }

            pub const fn width(self) -> u32 {
                1 << (self as u8 & 3)
            }
        }
    };
}

elements! {
    Int8 => JSON_INT8_ARRAY, 0, 1;
    Int16 => JSON_INT16_ARRAY, 0, 2;
    Int32 => JSON_INT32_ARRAY, 0, 4;
    BigInt64 => JSON_BIGINT64_ARRAY, 0, 8;
    Uint8 => JSON_BYTES, 1, 1;
    Uint16 => JSON_UINT16_ARRAY, 1, 2;
    Uint32 => JSON_UINT32_ARRAY, 1, 4;
    BigUint64 => JSON_BIGUINT64_ARRAY, 1, 8;
    Uint8Clamped => JSON_UINT8_CLAMPED_ARRAY, 2, 1;
    Float16 => JSON_FLOAT16_ARRAY, 2, 2;
    Float32 => JSON_FLOAT32_ARRAY, 2, 4;
    Float64 => JSON_FLOAT64_ARRAY, 2, 8;
}

impl ElementKind {
    pub const fn bigint(self) -> bool {
        matches!(self, Self::BigInt64 | Self::BigUint64)
    }
}

pub fn typed_array_bytes(length: impl TryInto<u32>, width: u32) -> Option<u32> {
    let bytes = length.try_into().ok()?.checked_mul(width)?;
    (bytes <= 1 << 30).then_some(bytes)
}

pub mod array {
    #[repr(C)]
    pub struct Header {
        pub len: u32,
        pub cap: u32,
        pub data: *mut u64,
        pub holes: *mut u8,
    }

    pub const MIN_CAPACITY: u32 = 4;
    pub const LEN: u32 = 0;
    pub const CAP: u32 = 4;
    pub const DATA: u32 = 8;
    /// Nullable hole bitset: bit `index % 8` of byte `index / 8` marks a missing element.
    pub const HOLES: u32 = 12;
    pub use super::native::{
        Elements, SLOT, byte_lengths, dense_capacity, dense_indices, dense_lengths,
        length_after_write,
    };
    /// Bytes of a hole bitset covering `capacity` elements.
    pub const fn hole_bytes(capacity: u32) -> u32 {
        capacity.div_ceil(8)
    }

    /// Whether `index` is marked in the hole bitset `holes`; a null bitset has no holes.
    ///
    /// # Safety
    /// `holes` is null or covers `index`.
    pub unsafe fn is_hole(holes: *const u8, index: u32) -> bool {
        !holes.is_null() && unsafe { *holes.add((index / 8) as usize) } & (1 << (index % 8)) != 0
    }

    const SCALAR_ELEMENTS: u32 = Elements::Scalar as u32;
    const REFERENCE_ELEMENTS: u32 = Elements::References as u32;

    impl Elements {
        /// Decode the element kind supplied by generated code.
        pub fn decode(references: u32) -> Self {
            match references {
                SCALAR_ELEMENTS => Self::Scalar,
                REFERENCE_ELEMENTS => Self::References,
                _ => panic!("invalid array element kind"),
            }
        }
    }
}

pub mod variant {
    pub const TAG: u32 = 0;
    pub const OWNER: u32 = 4;
    pub const VALUE: u32 = 8;
    pub const SIZE: u32 = 16;
    pub const JSON: u32 = SIZE;
    pub const RETAINED_SIZE: u32 = SIZE + 8;
}

/// String headers shared by runtime libraries and generated Wasm code. A string header is also
/// the JSON `STRING` node of its value: it starts with that kind, and its data, length and
/// scalar count sit where JSON nodes keep them, so boxing and unboxing a string are the identity.
pub mod string {
    pub use super::native::{MAX_STRING_UNITS, StringUnit};
    pub const KIND: u32 = 0;
    pub const FLAGS: u32 = 4;
    pub const DATA: u32 = 8;
    pub const LEN: u32 = 12;
    pub const SCALARS: u32 = 16;
    pub const BUFFER: u32 = 20;
    pub const OWNER: u32 = 24;
    pub const CURSOR_SCALAR: u32 = 32;
    pub const CURSOR_BYTE: u32 = 36;
    pub const SIZE: u32 = 40;

    /// The scalar formed by adjoining string edges. A zero edge has no retained unit.
    pub fn paired_scalar(high: u16, low: u16) -> Option<char> {
        if high == 0 || low == 0 {
            return None;
        }
        char::from_u32(0x10000 + ((u32::from(high) & 0x3ff) << 10) + (u32::from(low) & 0x3ff))
    }

    #[repr(C)]
    pub struct AppendBuffer {
        pub cap: u32,
        pub used: u32,
    }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Header {
        /// [crate::json::kind::STRING].
        pub kind: u32,
        /// [crate::json::ATOM] for a compiled property name.
        pub flags: u32,
        pub data: *mut u8,
        pub len: u32,
        pub scalars: u32,
        pub buffer: *mut AppendBuffer,
        pub owner: *mut u8,
        /// Surrogates eligible to pair at a concatenation boundary. Zero means absent.
        pub leading_low: u16,
        pub trailing_high: u16,
        pub cursor_scalar: u32,
        pub cursor_byte: u32,
    }

    impl Header {
        /// A header for `len` bytes with `scalars` scalars at `data`, kept alive by `owner`.
        pub const fn new(
            data: *mut u8,
            len: u32,
            scalars: u32,
            buffer: *mut AppendBuffer,
            owner: *mut u8,
        ) -> Self {
            Self {
                kind: crate::json::kind::STRING,
                flags: 0,
                data,
                len,
                scalars,
                buffer,
                owner,
                leading_low: 0,
                trailing_high: 0,
                cursor_scalar: 0,
                cursor_byte: 0,
            }
        }
    }
}

/// Headers shared by generated async frames and promise cancellation traversal.
pub mod async_frame {
    pub const KIND: u32 = 0;
    pub const STATE: u32 = 4;
    pub const PROMISE: u32 = 8;
    pub const AWAITED: u32 = 12;
    pub const PIN: u32 = 16;
    pub const OBSERVER: u32 = 24;
    pub const OBSERVER_SIZE: u32 = 32;
    pub const SLOTS: u32 = OBSERVER + OBSERVER_SIZE;
}

pub mod promise {
    pub const STATE: u32 = 0;
    pub const STATUS: u32 = 4;
    pub const VALUE: u32 = 8;
    pub const FULFILLED: u32 = 1;
    pub const REJECTED: u32 = 2;
    pub const OBSERVER_FRAME: u32 = 0;
    pub const COMBINATOR_KIND: u32 = u32::MAX;
    pub const FUTURE_WRITER_KIND: u32 = u32::MAX - 1;
}

pub mod exception {
    #[repr(C)]
    pub struct Exception {
        pub kind: u32,
        pub tag: u32,
        pub value: u64,
        pub cause: *mut u8,
        pub owner: *mut u8,
        /// Null until the error is first read as a dynamic value, then the object of its own
        /// properties, such as Node's `code`, and their only record: the first view moves the
        /// message and the cause there.
        pub properties: *mut u8,
        /// [HAS_CAUSE] when the error has its own `cause`, which may be `undefined`.
        pub flags: u32,
    }

    pub const KIND: u32 = 0;
    pub const TAG: u32 = 4;
    pub const VALUE: u32 = 8;
    pub const CAUSE: u32 = 16;
    pub const FLAGS: u32 = 28;
    /// The [Exception::flags] bit of an error made with a `cause` option.
    pub const HAS_CAUSE: u32 = 1;
    pub const TYPE_ERROR: u32 = 1;
    pub const RANGE_ERROR: u32 = 2;
    pub const ERROR: u32 = 3;
    pub const REFERENCE_ERROR: u32 = 6;
    pub const SYNTAX_ERROR: u32 = 7;
    pub const SUPPRESSED_ERROR: u32 = 8;
    pub const INVALID_CHARACTER_ERROR: u32 = 9;
    pub const TAG_UNDEFINED: u32 = 5;
    pub const TAG_NULL: u32 = 6;
    pub const TAG_JSON: u32 = 7;
    /// Native payloads get a tag for each logical type and specialized storage layout.
    pub const FIRST_TYPED_RECEIVER: u32 = TAG_JSON + 1;
    pub const THROWN_VALUE: u32 = 4;
    pub const TAG_NUMBER: u32 = 1;
    pub const TAG_BOOLEAN: u32 = 2;
    pub const TAG_STRING: u32 = 3;
    pub const TAG_BIGINT: u32 = 4;

    /// The native error kinds, by ascending status: exception objects of these statuses are
    /// `Error`s with a message, named by this stem and `Error`. `true` marks `DOMException`s.
    pub const NATIVE_ERRORS: [(u32, &str, bool); 7] = [
        (TYPE_ERROR, "Type", false),
        (RANGE_ERROR, "Range", false),
        (ERROR, "", false),
        (REFERENCE_ERROR, "Reference", false),
        (SYNTAX_ERROR, "Syntax", false),
        (SUPPRESSED_ERROR, "Suppressed", false),
        (INVALID_CHARACTER_ERROR, "InvalidCharacter", true),
    ];
    /// The statuses of [NATIVE_ERRORS] as bits, and of its `DOMException`s.
    pub const ERRORS: u32 = statuses(false);
    pub const DOM_EXCEPTIONS: u32 = statuses(true);

    const fn statuses(only_dom_exceptions: bool) -> u32 {
        let (mut bits, mut rest) = (0, NATIVE_ERRORS.as_slice());
        while let [(status, _, dom_exception), tail @ ..] = rest {
            assert!(bits >> *status == 0, "native error statuses must ascend");
            bits |= ((*dom_exception || !only_dom_exceptions) as u32) << *status;
            rest = tail;
        }
        bits
    }

    /// Whether `status` is one of the `statuses` bits.
    pub const fn is(statuses: u32, status: u32) -> bool {
        status < u32::BITS && (statuses >> status) & 1 != 0
    }

    pub fn error_kind(name: &[u8]) -> Option<u32> {
        let stem = name.strip_suffix(b"Error")?;
        (0..u32::BITS).find(|&kind| {
            !is(DOM_EXCEPTIONS, kind)
                && error_stem(kind).is_some_and(|known| known.as_bytes() == stem)
        })
    }

    pub fn error_statuses(name: &[u8]) -> Option<u32> {
        match name {
            b"Error" => Some(ERRORS),
            b"DOMException" => Some(DOM_EXCEPTIONS),
            _ => error_kind(name).map(|kind| 1 << kind),
        }
    }

    /// The stem of the name of the native error kind of `status`.
    pub fn error_stem(status: u32) -> Option<&'static str> {
        if !is(ERRORS, status) {
            return None;
        }
        // Rows ascend by status, so the row of `status` counts the statuses below it.
        let row = (ERRORS & ((1 << status) - 1)).count_ones() as usize;
        // SAFETY: each set bit names exactly one row.
        Some(unsafe { table_text(row) })
    }

    crate::utf8::linked_text!(native_error_stems, "error-names", u8, NATIVE_ERRORS, row => row.1);
}

pub mod foreign {
    pub const AREA: u32 = 0;
    pub const OWNERS: u32 = 4;
    pub const KIND: u32 = 8;
    pub const RETURNED: u32 = 12;
    pub const SCOPE: u32 = 16;
    pub const SIZE: u32 = 20;
}

pub mod future_read {
    pub const HANDLE: u32 = 0;
    pub const KIND: u32 = 4;
    pub const PROMISE: u32 = 8;
    pub const AREA: u32 = 12;
}

pub mod future_write {
    pub const KIND_TAG: u32 = 0;
    pub const WRITER_ID: u32 = 4;
    pub const STATE: u32 = 8;
    pub const WRITABLE: u32 = 12;
    pub const READABLE: u32 = 16;
    pub const SOURCE: u32 = 20;
    pub const AREA: u32 = 24;
    pub const OWNERS: u32 = 28;
    pub const WAITING_PROMISE: u32 = 0;
    pub const WRITING: u32 = 1;
}

pub mod roots {
    pub const TOP: u32 = 0;
    pub const BOTTOM: u32 = 4;
    pub const LIMIT: u32 = 8;
}

mod native;
pub use native::{ALLOCATION_HEADER, ALLOCATION_PAGE};

/// Native storage descriptors shared by cause reflection and JSON.
/// Descriptor references carry absence flags in their low bits.
pub mod descriptor {
    pub use super::native::{
        Alternatives, COPY_ELEMENT, COPY_FIELD, COPY_ROOT, FIRST_HEAD, HEADS, NUMBER_HEAD,
        PathOrder, Repr, Sentinel, UNDEFINED_BITS, UNDEFINED_BOOL, UnionKey, boxed_word,
        json_float, member_head, unbox_word,
    };
    use super::{array::Elements, numeric::Integer};
    pub use crate::json::Absent;

    /// # Safety
    /// The descriptor holds a count followed by that many (class head, schema) pairs.
    pub unsafe fn union_members<'a>(schema: *const u32) -> &'a [[u32; 2]] {
        unsafe { core::slice::from_raw_parts(schema.add(2).cast(), *schema.add(1) as usize) }
    }

    /// # Safety
    /// `schema` points to a projected array header of six aligned words.
    /// The next `schema[3]` words stay readable and immutable for `'a`.
    pub unsafe fn sequence_fields<'a>(
        schema: *const u32,
    ) -> (crate::json::sequence::Bounds, &'a [u32]) {
        unsafe {
            let fields = core::slice::from_raw_parts(schema.add(6), *schema.add(3) as usize);
            let bounds = crate::json::sequence::Bounds {
                required: *schema.add(4),
                rest: *schema.add(5),
            };
            (bounds, fields)
        }
    }

    #[derive(Copy, Clone)]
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
        ($width:ident; $($kind:ident = $code:literal => $repr:expr, $codec:ident;)+) => {
            $(pub const $kind: u32 = $code;)+

            impl Codec {
                pub fn by_kind() -> impl Iterator<Item = Self> {
                    let last = [$($kind,)+].into_iter().fold(0, u32::max);
                    (0..=last).map(Self::of)
                }

                #[inline(always)]
                pub const fn of(kind: u32) -> Self {
                    match kind {
                        $($kind => Self::$codec,)+
                        _ => Self::Opaque,
                    }
                }
            }

            impl Repr {
                pub fn decode(kind: u32, $width: u32) -> Self {
                    match kind {
                        $($kind => $repr,)+
                        _ if crate::collections::IteratorView::from_descriptor(kind).is_some() => Self::Ref,
                        _ => panic!("invalid native descriptor"),
                    }
                }
            }
        };
    }

    descriptors! {
        width;
        NUMBER = 1 => Self::F64, Number;
        BOOLEAN = 2 => Self::Bool, Boolean;
        STRING = 3 => Self::Ref, String;
        RECORD = 4 => Self::Ref, Aggregate;
        ARRAY = 5 => Self::Ref, Aggregate;
        EXCEPTION = 6 => Self::Ref, Opaque;
        SIGNED_INT = 8 => Self::integer(width, true), Signed;
        UNSIGNED_INT = 9 => Self::integer(width, false), Unsigned;
        JSON_VALUE = 10 => Self::Ref, Value;
        JSON_TUPLE = 12 => Self::Ref, Aggregate;
        JSON_VARIANT = 13 => Self::Ref, Aggregate;
        JSON_DICTIONARY = 15 => Self::Ref, Aggregate;
        JSON_DATE = 16 => Self::Ref, Opaque;
        JSON_BIGINT = 17 => Self::Ref, Opaque;
        JSON_VALUE_UNION = 18 => Self::VALUE_UNION, Aggregate;
        JSON_CHOICE = 49 => Self::Ref, Aggregate;
        JSON_MAP = 19 => Self::Ref, Opaque;
        JSON_SET = 20 => Self::Ref, Opaque;
        JSON_BYTES = 21 => Self::Ref, Opaque;
        JSON_BUFFER = 22 => Self::Ref, Opaque;
        JSON_DATA_VIEW = 23 => Self::Ref, Opaque;
        JSON_REGEX = 24 => Self::Ref, Opaque;
        JSON_OPAQUE = 25 => Self::Ref, Opaque;
        JSON_WEAK_COLLECTION = 34 => Self::Ref, Opaque;
        JSON_INT32_ARRAY = 35 => Self::Ref, Opaque;
        JSON_PROMISE = 36 => Self::Ref, Opaque;
        JSON_READ_RESULT = 37 => Self::Ref, Opaque;
        JSON_NEVER = 38 => crate::json::sequence::empty_repr(width), Empty;
        JSON_UINT8_CLAMPED_ARRAY = 39 => Self::Ref, Opaque;
        JSON_INT8_ARRAY = 40 => Self::Ref, Opaque;
        JSON_UINT16_ARRAY = 41 => Self::Ref, Opaque;
        JSON_INT16_ARRAY = 42 => Self::Ref, Opaque;
        JSON_UINT32_ARRAY = 43 => Self::Ref, Opaque;
        JSON_FLOAT16_ARRAY = 44 => Self::Ref, Opaque;
        JSON_FLOAT32_ARRAY = 45 => Self::Ref, Opaque;
        JSON_FLOAT64_ARRAY = 46 => Self::Ref, Opaque;
        JSON_BIGINT64_ARRAY = 47 => Self::Ref, Opaque;
        JSON_BIGUINT64_ARRAY = 48 => Self::Ref, Opaque;
    }

    impl Repr {
        fn integer(width: u32, signed: bool) -> Self {
            match Integer::new(width, signed) {
                Some(domain) => Self::Integer(domain),
                None => panic!("invalid native integer width"),
            }
        }

        pub fn elements(self) -> Elements {
            match self {
                Self::Ref | Self::Boxed => Elements::References,
                Self::Bool | Self::F64 | Self::Integer(_) => Elements::Scalar,
            }
        }

        pub fn normalize(self, bits: u64) -> u64 {
            match self {
                Self::F64 | Self::Boxed => bits,
                Self::Ref | Self::Bool => bits as u32 as u64,
                Self::Integer(domain) => domain.normalize(bits),
            }
        }

        pub fn absence(self, bits: u64, flags: u32) -> Option<Absent> {
            Absent::decode(self, bits).filter(|missing| missing.allowed(flags))
        }

        pub fn number(self, bits: u64) -> Option<f64> {
            match self {
                Self::F64 => Some(f64::from_bits(bits)),
                Self::Integer(domain) if domain.signed() => Some(bits as i64 as f64),
                Self::Integer(_) => Some(bits as f64),
                Self::Ref | Self::Bool | Self::Boxed => None,
            }
        }
    }

    /// # Safety
    /// The schema points to two aligned words in Wasm memory. Its low
    /// bits carry the absence flags of the enclosing field.
    pub unsafe fn header(schema: u32) -> (u32, Repr) {
        let [kind, detail] = unsafe { *((schema & SCHEMA_MASK as u32) as *const [u32; 2]) };
        (kind, Repr::decode(kind, detail))
    }

    pub const UNDEFINED_ALLOWED: u32 = 1;
    pub const NULL_ALLOWED: u32 = 2;
    pub const ABSENCE_MASK: u32 = UNDEFINED_ALLOWED | NULL_ALLOWED;
    pub const SCHEMA_MASK: i32 = !(ABSENCE_MASK as i32);
    pub const UNDEFINED_REF: i32 = Absent::Undefined as i32;
    pub const NULL_REF: i32 = Absent::Null as i32;
    pub const OMITTED_REF: i32 = Absent::Omitted as i32;

    impl Absent {
        pub fn number(self) -> f64 {
            match self.class() {
                crate::json::ValueClass::Null => 0.0,
                _ => f64::NAN,
            }
        }

        fn flag(self) -> u32 {
            match self {
                Self::Null => NULL_ALLOWED,
                Self::Undefined | Self::Omitted => UNDEFINED_ALLOWED,
            }
        }

        pub fn allowed(self, descriptor: u32) -> bool {
            descriptor & self.flag() != 0
        }
    }

    pub const VARIANT_TAG: i32 = -1;
    pub const TYPE_MISMATCH: i32 = -2;
    pub const SCHEMA_FAILURE: i32 = -3;
    pub const SCHEMA_MISMATCH: &str = "JSON value does not match the declared schema";
    pub const NOT_NUMBER: &str = "JSON value is not a number";
    pub const fn failure_messages(graph_numbers: bool) -> [&'static str; 3] {
        let mismatch = if graph_numbers {
            NOT_NUMBER
        } else {
            SCHEMA_MISMATCH
        };
        [
            "JSON tag is not a case of the declared variant",
            "value does not match the declared JSON type",
            mismatch,
        ]
    }
    pub const COPY_CHILDREN: i32 = 1;

    pub const FIELDS: u32 = 8;
    pub const FIELD_SIZE: u32 = 12;
    pub const FIELD_SCHEMA: u32 = 4;
    pub const FIELD_OFFSET: u32 = 8;
    pub const DICTIONARY_VALUE_SCHEMA: u32 = FIELDS + FIELD_SIZE + FIELD_SCHEMA;
    pub const DICTIONARY_VALUE_OFFSET: u32 = FIELDS + FIELD_SIZE + FIELD_OFFSET;
}

#[path = "layout/regex.rs"]
pub mod regex;

pub mod numeric;
pub mod range;

/// Signed magnitude with higher little-endian words following the inline magnitude.
#[derive(PartialEq)]
#[repr(C)]
pub struct Integer {
    pub negative: u32,
    pub extra_len: u32,
    pub magnitude: u64,
}

/// Field offsets of [Integer] for generated code.
pub mod bigint {
    use super::Integer;
    pub const NEGATIVE: u32 = core::mem::offset_of!(Integer, negative) as u32;
    pub const EXTRA_LEN: u32 = core::mem::offset_of!(Integer, extra_len) as u32;
    pub const MAGNITUDE: u32 = core::mem::offset_of!(Integer, magnitude) as u32;
    pub const SIZE: u32 = core::mem::size_of::<Integer>() as u32;
}

/// The first store initializes the cell and registers a reference cell with the collector.
pub mod cell {
    pub const INITIALIZED: u32 = 8;
}

impl Integer {
    pub fn from_bits(bits: u64, signed: bool) -> Self {
        let negative = signed && (bits as i64) < 0;
        Self {
            magnitude: if negative { bits.wrapping_neg() } else { bits },
            negative: u32::from(negative),
            extra_len: 0,
        }
    }

    pub fn bits(&self) -> u64 {
        if self.negative == 0 {
            self.magnitude
        } else {
            self.magnitude.wrapping_neg()
        }
    }

    pub fn is_zero(&self) -> bool {
        self.magnitude == 0 && self.extra_len == 0
    }

    /// # Safety
    /// The allocation must contain the declared number of trailing limbs.
    pub unsafe fn limbs(&self) -> &[u32] {
        unsafe {
            core::slice::from_raw_parts(
                core::ptr::addr_of!(self.magnitude).cast(),
                2 + self.extra_len as usize,
            )
        }
    }
}
