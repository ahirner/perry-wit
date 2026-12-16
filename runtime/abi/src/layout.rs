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
    pub const NUMERIC_SLOT: u32 = super::array::NUMERIC_SLOT;

    pub const fn field(index: usize) -> u32 {
        HEADER + SLOT * index as u32
    }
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
    pub const SLOT: u32 = 8;
    pub const NUMERIC_SLOT: u32 = size_of::<super::descriptor::NativeValue>() as u32;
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

    const SCALAR_ELEMENTS: u32 = 0;
    const REFERENCE_ELEMENTS: u32 = 1;
    pub const NUMERIC_ELEMENTS: u32 = 2;

    /// The element representation of an array, decoded from the `references` flag compiled code
    /// passes (`*_ELEMENTS`).
    #[derive(Clone, Copy, PartialEq, Eq)]
    #[repr(u32)]
    pub enum Elements {
        /// Opaque 8-byte slots: `f64`, booleans or fixed-width integers.
        Scalar = SCALAR_ELEMENTS,
        /// 8-byte slots holding a reference in the low half, traced precisely.
        References = REFERENCE_ELEMENTS,
        /// Opaque 16-byte slots holding a numeric tag and payload.
        Numeric = NUMERIC_ELEMENTS,
    }

    impl Elements {
        /// Decode the element kind supplied by generated code.
        pub fn decode(references: u32) -> Self {
            match references {
                SCALAR_ELEMENTS => Self::Scalar,
                REFERENCE_ELEMENTS => Self::References,
                NUMERIC_ELEMENTS => Self::Numeric,
                _ => panic!("invalid array element kind"),
            }
        }

        /// Bytes per element slot.
        pub fn stride(self) -> u32 {
            match self {
                Self::Scalar | Self::References => SLOT,
                Self::Numeric => NUMERIC_SLOT,
            }
        }

        /// `u64` words per element slot.
        pub fn words(self) -> usize {
            (self.stride() / SLOT) as usize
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

/// Native storage descriptors shared by cause reflection and JSON.
/// Descriptor references carry absence flags in their low bits.
pub mod descriptor {
    use super::{array::Elements, numeric::Integer};

    /// A native value occupies one word, or a numeric tag and its payload.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Repr {
        F64,
        Bool,
        Ref,
        Integer(Integer),
        Numeric,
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
        JSON_NUMERIC = 11 => Self::Numeric, Number;
        JSON_TUPLE = 12 => Self::Ref, Aggregate;
        JSON_VARIANT = 13 => Self::Ref, Aggregate;
        JSON_DICTIONARY = 15 => Self::Ref, Aggregate;
        JSON_DATE = 16 => Self::Ref, Opaque;
        JSON_BIGINT = 17 => Self::Ref, Opaque;
        JSON_VALUE_UNION = 18 => Self::Ref, Aggregate;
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
        JSON_NEVER = 38 => Self::F64, Empty;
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
                Self::Numeric => Elements::Numeric,
                Self::Ref => Elements::References,
                Self::Bool | Self::F64 | Self::Integer(_) => Elements::Scalar,
            }
        }

        fn normalize(self, bits: u64) -> u64 {
            match self {
                Self::F64 | Self::Numeric => bits,
                Self::Ref | Self::Bool => bits as u32 as u64,
                Self::Integer(domain) => domain.normalize(bits),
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

    pub enum Sentinel {
        FloatBits(u64),
        Word(i32),
        Tag(i32),
    }

    impl Sentinel {
        pub fn payload(self) -> u64 {
            match self {
                Self::FloatBits(bits) => bits,
                Self::Word(word) => word as u64,
                Self::Tag(_) => 0,
            }
        }
    }

    /// Tagged numeric slots and decoder results share this layout.
    /// Other slots contain just the payload.
    #[repr(C)]
    #[derive(Copy, Clone)]
    pub struct NativeValue {
        pub tag: i32,
        pub bits: u64,
    }

    pub const VALUE_TAG: u32 = core::mem::offset_of!(NativeValue, tag) as u32;
    pub const VALUE_BITS: u32 = core::mem::offset_of!(NativeValue, bits) as u32;

    impl NativeValue {
        pub const fn word(bits: u64) -> Self {
            Self {
                bits,
                tag: super::numeric::FLOAT,
            }
        }

        /// # Safety
        /// The address holds a live slot for the supplied representation.
        pub unsafe fn read(at: *const u8, elements: Elements) -> Self {
            unsafe {
                if elements == Elements::Numeric {
                    at.cast::<Self>().read_unaligned()
                } else {
                    Self::word(at.cast::<u64>().read_unaligned())
                }
            }
        }

        /// # Safety
        /// The address is writable for the supplied representation.
        pub unsafe fn write(self, at: *mut u8, elements: Elements) {
            unsafe {
                if elements == Elements::Numeric {
                    at.cast::<Self>().write_unaligned(self);
                } else {
                    at.cast::<u64>().write_unaligned(self.bits);
                }
            }
        }
        pub fn normalized(self, repr: Repr) -> Self {
            Self {
                bits: repr.normalize(self.bits),
                ..self
            }
        }

        pub fn absence(self, repr: Repr, flags: u32) -> Option<Absent> {
            Absent::decode(repr, self.bits, self.tag)
                .filter(|missing| repr == Repr::Numeric || missing.allowed(flags))
        }

        pub fn number(self, repr: Repr) -> Option<crate::number::Number> {
            use super::numeric::Tag;
            let tag = match repr {
                Repr::F64 => Tag::Float,
                Repr::Integer(domain) => Tag::try_from(domain.tag()).ok()?,
                Repr::Numeric => Tag::try_from(self.tag).ok()?,
                Repr::Ref | Repr::Bool => return None,
            };
            Some(crate::number::Number::from_numeric(tag, self.bits))
        }
    }

    pub const UNDEFINED_ALLOWED: u32 = 1;
    pub const NULL_ALLOWED: u32 = 2;
    pub const ABSENCE_MASK: u32 = UNDEFINED_ALLOWED | NULL_ALLOWED;
    pub const SCHEMA_MASK: i32 = !(ABSENCE_MASK as i32);
    pub const UNDEFINED_BITS: u64 = 0x7ff0_0000_0000_0001;
    pub const UNDEFINED_BOOL: i32 = 2;
    pub const NULL_REF: i32 = Absent::Null as i32;

    /// A native slot distinguishes a present `undefined` from a deleted property.
    #[derive(Copy, Clone, PartialEq, Eq)]
    pub enum Absent {
        Undefined,
        Null,
        Omitted,
    }

    impl Absent {
        pub const fn tag(self) -> i32 {
            super::numeric::UNDEFINED + self as i32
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

        pub fn from_tag(tag: i32) -> Option<Self> {
            Self::from_offset(tag.wrapping_sub(super::numeric::UNDEFINED) as u64)
        }

        fn from_offset(offset: u64) -> Option<Self> {
            match offset {
                0 => Some(Self::Undefined),
                1 => Some(Self::Null),
                2 => Some(Self::Omitted),
                _ => None,
            }
        }

        fn decode(repr: Repr, bits: u64, tag: i32) -> Option<Self> {
            match Self::Undefined.bits(repr)? {
                Sentinel::Tag(_) => Self::from_tag(tag),
                base => Self::from_offset(bits.wrapping_sub(base.payload())),
            }
        }

        pub fn bits(self, repr: Repr) -> Option<Sentinel> {
            Some(match repr {
                Repr::F64 => Sentinel::FloatBits(UNDEFINED_BITS + self as u64),
                Repr::Bool => Sentinel::Word(UNDEFINED_BOOL + self as i32),
                Repr::Ref => Sentinel::Word(self as i32),
                Repr::Numeric => Sentinel::Tag(self.tag()),
                Repr::Integer(_) => return None,
            })
        }
    }

    macro_rules! failures {
        ($($code:ident => $text:literal,)+) => {
            #[allow(non_camel_case_types)]
            enum Failure { $($code,)+ }
            $(pub const $code: i32 = -1 - Failure::$code as i32;)+
            pub const FAILURE_MESSAGES: &[&str] = &[$($text,)+];
        }
    }
    failures! {
        COPY_UNDEFINED => "undefined value is not valid in JSON at this position",
        COPY_ABSENT => "unexpected absent value in JSON copy",
        COPY_NONFINITE => "non-finite number is not valid for non-nullable target schema",
        VARIANT_TAG => "JSON tag is not a case of the declared variant",
        TYPE_MISMATCH => "value does not match the declared JSON type",
    }
    pub const COPY_CHILDREN: i32 = 1;

    pub const COPY_ROOT: i32 = 0;
    pub const COPY_FIELD: i32 = 1;
    pub const COPY_ELEMENT: i32 = 2;

    pub const FIELDS: u32 = 8;
    pub const FIELD_SIZE: u32 = 12;
    pub const FIELD_SCHEMA: u32 = 4;
    pub const FIELD_OFFSET: u32 = 8;
    pub const DICTIONARY_VALUE_SCHEMA: u32 = FIELDS + FIELD_SIZE + FIELD_SCHEMA;
    pub const DICTIONARY_VALUE_OFFSET: u32 = FIELDS + FIELD_SIZE + FIELD_OFFSET;

    const _: () = {
        assert!(super::numeric::NULL == Absent::Null.tag());
        assert!(super::numeric::OMITTED == Absent::Omitted.tag());
    };
}

#[path = "layout/regex.rs"]
pub mod regex;

pub mod numeric {
    macro_rules! tags {
        ($($name:ident = $value:literal as $raw:ident),+ $(,)?) => {
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            #[repr(i32)]
            pub enum Tag { $($name = $value),+ }
            $(pub const $raw: i32 = Tag::$name as i32;)+
            impl TryFrom<i32> for Tag {
                type Error = i32;
                fn try_from(tag: i32) -> Result<Self, i32> {
                    match tag { $($value => Ok(Self::$name),)+ other => Err(other) }
                }
            }
        }
    }
    tags! {
        Float = 0 as FLOAT, Signed = 1 as SIGNED, Unsigned = 2 as UNSIGNED,
        Undefined = 3 as UNDEFINED, Null = 4 as NULL, Omitted = 5 as OMITTED,
        U8 = 6 as U8, S8 = 7 as S8, U16 = 8 as U16, S16 = 9 as S16,
        U32 = 10 as U32, S32 = 11 as S32, U64 = 12 as U64, S64 = 13 as S64,
    }

    impl Tag {
        pub fn fixed(self) -> Option<Integer> {
            ((self as i32) >= U8).then_some(Integer(self as u8))
        }

        pub fn integer_signed(self) -> Option<bool> {
            match self {
                Self::Signed => Some(true),
                Self::Unsigned => Some(false),
                _ => self.fixed().map(Integer::signed),
            }
        }
    }

    /// The eight fixed-width integer carriers, in ABI tag order.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Integer(u8);

    impl Integer {
        pub const U8: Self = Self(U8 as u8);
        pub const I8: Self = Self(S8 as u8);
        pub const U16: Self = Self(U16 as u8);
        pub const I16: Self = Self(S16 as u8);
        pub const U32: Self = Self(U32 as u8);
        pub const I32: Self = Self(S32 as u8);
        pub const U64: Self = Self(U64 as u8);
        pub const I64: Self = Self(S64 as u8);

        pub fn new(bits: u32, signed: bool) -> Option<Self> {
            let unsigned = match bits {
                8 => U8,
                16 => U16,
                32 => U32,
                64 => U64,
                _ => return None,
            };
            Some(Self(unsigned as u8 + u8::from(signed)))
        }

        pub fn tag(self) -> i32 {
            i32::from(self.0)
        }
        pub fn bits(self) -> u32 {
            8 << ((self.0 - U8 as u8) / 2)
        }
        pub fn signed(self) -> bool {
            self.0 & 1 != 0
        }

        pub fn normalize(self, bits: u64) -> u64 {
            let shift = 64 - self.bits();
            let high = bits << shift;
            if self.signed() {
                ((high as i64) >> shift) as u64
            } else {
                high >> shift
            }
        }

        pub fn limits(self) -> (i128, i128) {
            let end = 1i128 << (self.bits() - u32::from(self.signed()));
            (if self.signed() { -end } else { 0 }, end - 1)
        }

        pub fn covers(self, (lower, upper): (i128, i128)) -> bool {
            let (min, max) = self.limits();
            lower >= min && upper <= max
        }

        pub fn common(self, other: Self) -> Self {
            let wider = self.max(other);
            if self.signed() == other.signed() {
                return wider;
            }
            let unsigned = if self.signed() { other } else { self };
            if unsigned == Self::U64 {
                return unsigned;
            }
            // The next wider signed tag follows the unsigned tag by three.
            wider.max(Self(unsigned.0 + 3))
        }

        pub fn register(self) -> Self {
            self.max(if self.signed() { Self::I32 } else { Self::U32 })
        }

        pub fn unconstrained(self) -> Self {
            if self.signed() { Self::I64 } else { Self::U64 }
        }
    }
}

/// Signed magnitude with higher little-endian words following the inline magnitude.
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
