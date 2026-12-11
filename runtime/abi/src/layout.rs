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
    pub const NUMERIC_SLOT: u32 = 16;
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
        /// Decode the ABI flag, trapping if `references` is outside `{0, 1}`.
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
    /// The owner starts with a count and sorted offsets of unpaired UTF-16 units.
    pub const UNPAIRED: u32 = 2;

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct Unpaired {
        pub offset: u32,
        pub unit: u16,
    }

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
        pub offset: u32,
        pub cursor_scalar: u32,
        pub cursor_byte: u32,
    }

    impl Header {
        /// Entries within this view, with byte offsets relative to the allocation owner.
        ///
        /// # Safety
        /// The header and its owner must remain live and satisfy the runtime string layout.
        pub unsafe fn unpaired(&self) -> &[Unpaired] {
            if self.flags & UNPAIRED == 0 {
                return &[];
            }
            unsafe {
                let count = self.owner.cast::<u32>().read();
                let entries = core::slice::from_raw_parts(
                    self.owner.add(4).cast::<Unpaired>(),
                    count as usize,
                );
                let start = entries.partition_point(|entry| entry.offset < self.offset);
                let end = entries.partition_point(|entry| entry.offset < self.offset + self.len);
                &entries[start..end]
            }
        }

        /// Code points of the guest string, including isolated UTF-16 surrogate values.
        ///
        /// # Safety
        /// The header, UTF-8 bytes and optional unit table must remain live.
        pub unsafe fn code_points(&self) -> impl Iterator<Item = u32> + '_ {
            let bytes = unsafe { core::slice::from_raw_parts(self.data, self.len as usize) };
            let text = unsafe { core::str::from_utf8_unchecked(bytes) };
            let mut units = unsafe { self.unpaired() }.iter().peekable();
            text.char_indices().map(move |(offset, ch)| {
                units
                    .next_if(|unit| unit.offset == self.offset + offset as u32)
                    .map_or(ch as u32, |unit| u32::from(unit.unit))
            })
        }

        /// # Safety
        /// Both headers and their backing storage are live runtime strings.
        pub unsafe fn compare(&self, other: &Self) -> core::cmp::Ordering {
            unsafe {
                if (self.flags | other.flags) & UNPAIRED != 0 {
                    self.code_points().cmp(other.code_points())
                } else {
                    let bytes = |s: &Self| core::slice::from_raw_parts(s.data, s.len as usize);
                    bytes(self).cmp(bytes(other))
                }
            }
        }

        /// A header for `len` bytes with `scalars` scalars at `data`, kept alive by `owner`.
        pub const fn new(
            data: *mut u8,
            len: u32,
            scalars: u32,
            buffer: *mut AppendBuffer,
            owner: *mut u8,
            offset: u32,
        ) -> Self {
            Self {
                kind: crate::json::kind::STRING,
                flags: 0,
                data,
                len,
                scalars,
                buffer,
                owner,
                offset,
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

    /// The stem of the name of the native error kind of `status`.
    pub fn error_stem(status: u32) -> Option<&'static str> {
        if !is(ERRORS, status) {
            return None;
        }
        // Rows ascend by status, so the row of `status` counts the statuses below it.
        let row = (ERRORS & ((1 << status) - 1)).count_ones() as usize;
        // SAFETY: the linked artifact returns its immutable static table.
        let NativeErrorNames { stems, ends } = unsafe { &*native_error_stems() };
        // SAFETY: a row's stem spans from the end of the previous stem to its own end.
        unsafe {
            let (start, end) = (*ends.get_unchecked(row), *ends.get_unchecked(row + 1));
            let stem = stems.get_unchecked(usize::from(start)..usize::from(end));
            Some(core::str::from_utf8_unchecked(stem))
        }
    }

    #[repr(C)]
    struct NativeErrorNames {
        stems: [u8; STEM_BYTES],
        ends: [u8; NATIVE_ERRORS.len() + 1],
    }

    // The guest linker supplies one name table when formatting is reachable.
    #[cfg(all(target_arch = "wasm32", not(feature = "error-names")))]
    #[link(wasm_import_module = "__perry_helper")]
    unsafe extern "C" {
        fn native_error_stems() -> *const NativeErrorNames;
    }

    #[cfg(any(not(target_arch = "wasm32"), feature = "error-names"))]
    #[cfg_attr(target_arch = "wasm32", unsafe(no_mangle))]
    unsafe extern "C" fn native_error_stems() -> *const NativeErrorNames {
        static NAMES: NativeErrorNames = {
            let mut stems = [0; STEM_BYTES];
            let mut ends = [0; NATIVE_ERRORS.len() + 1];
            let mut row = 0;
            while row < NATIVE_ERRORS.len() {
                let (stem, start) = (NATIVE_ERRORS[row].1.as_bytes(), ends[row] as usize);
                let (_, free) = stems.split_at_mut(start);
                free.split_at_mut(stem.len()).0.copy_from_slice(stem);
                ends[row + 1] = (start + stem.len()) as u8;
                row += 1;
            }
            NativeErrorNames { stems, ends }
        };
        &NAMES
    }
    const STEM_BYTES: usize = {
        let (mut bytes, mut rest) = (0, NATIVE_ERRORS.as_slice());
        while let [(_, stem, _), tail @ ..] = rest {
            (bytes, rest) = (bytes + stem.len(), tail);
        }
        assert!(bytes <= u8::MAX as usize, "stem ends must fit a byte");
        bytes
    };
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
    pub const NUMBER: u32 = 1;
    pub const BOOLEAN: u32 = 2;
    pub const STRING: u32 = 3;
    pub const RECORD: u32 = 4;
    pub const ARRAY: u32 = 5;
    pub const EXCEPTION: u32 = 6;
    pub const SIGNED_INT: u32 = 8;
    pub const UNSIGNED_INT: u32 = 9;
    pub const JSON_VALUE: u32 = 10;
    pub const JSON_NUMERIC: u32 = 11;
    pub const JSON_TUPLE: u32 = 12;
    pub const JSON_VARIANT: u32 = 13;
    pub const JSON_DICTIONARY: u32 = 15;
    pub const JSON_DATE: u32 = 16;
    pub const JSON_BIGINT: u32 = 17;
    pub const JSON_VALUE_UNION: u32 = 18;
    pub const JSON_MAP: u32 = 19;
    pub const JSON_SET: u32 = 20;
    pub const JSON_BYTES: u32 = 21;
    pub const JSON_BUFFER: u32 = 22;
    pub const JSON_DATA_VIEW: u32 = 23;
    pub const JSON_REGEX: u32 = 24;
    pub const JSON_OPAQUE: u32 = 25;
    pub const JSON_ARRAY_VALUES: u32 = 26;
    pub const JSON_ARRAY_KEYS: u32 = 27;
    pub const JSON_ARRAY_ENTRIES: u32 = 28;
    pub const JSON_COLLECTION_VALUES: u32 = 29;
    pub const JSON_COLLECTION_KEYS: u32 = 30;
    pub const JSON_COLLECTION_ENTRIES: u32 = 31;
    pub const JSON_WEAK_COLLECTION: u32 = 32;
    pub const JSON_INT32_ARRAY: u32 = 33;

    pub const BRAND_MISMATCH: i32 = -5;
    pub const UNDEFINED_ALLOWED: u32 = 1;
    pub const NULL_ALLOWED: u32 = 2;
    pub const ABSENCE_MASK: u32 = UNDEFINED_ALLOWED | NULL_ALLOWED;
    pub const SCHEMA_MASK: i32 = !(ABSENCE_MASK as i32);
    pub const UNDEFINED_BITS: u64 = 0x7ff0_0000_0000_0001;
    pub const OMITTED_BITS: u64 = 0x7ff0_0000_0000_0003;
    pub const UNDEFINED_BOOL: i32 = 2;
    pub const OMITTED_BOOL: i32 = 4;
    pub const NULL_REF: i32 = 1;
    pub const OMITTED_REF: i32 = 2;
    pub const COPY_UNDEFINED: i32 = -1;
    pub const COPY_ABSENT: i32 = -2;
    pub const COPY_NONFINITE: i32 = -3;
    pub const VARIANT_TAG: i32 = -4;

    pub const FIELDS: u32 = 8;
    pub const FIELD_SIZE: u32 = 12;
    pub const FIELD_SCHEMA: u32 = 4;
    pub const FIELD_OFFSET: u32 = 8;
    pub const DICTIONARY_VALUE_SCHEMA: u32 = FIELDS + FIELD_SIZE + FIELD_SCHEMA;
    pub const DICTIONARY_VALUE_OFFSET: u32 = FIELDS + FIELD_SIZE + FIELD_OFFSET;

    const _: () = {
        assert!(OMITTED_BITS == UNDEFINED_BITS + 2);
        assert!(OMITTED_BOOL == UNDEFINED_BOOL + 2 && OMITTED_REF == 2);
        assert!(super::numeric::NULL == super::numeric::UNDEFINED + 1);
        assert!(super::numeric::OMITTED == super::numeric::UNDEFINED + 2);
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
                Self::Float | Self::Null | Self::Undefined | Self::Omitted => None,
                _ => Some(self as i32 & 1 != 0),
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

/// A module cell: the value, then whether it is initialized and whether the collector knows it.
pub mod cell {
    pub const INITIALIZED: u32 = 8;
    pub const REGISTERED: u32 = 12;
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
