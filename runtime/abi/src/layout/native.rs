use super::numeric::{Integer, Interval};
use crate::join::Monotone;
use crate::json::Absent;

pub const SLOT: u32 = 8;

/// Wasm32 heap pages round allocations up after the two-word header.
pub const ALLOCATION_PAGE: u32 = 1024;
pub const ALLOCATION_HEADER: u32 = 8;

/// Node's 64-bit `buffer.constants.MAX_STRING_LENGTH` counts UTF-16 code units.
pub const MAX_STRING_UNITS: u32 = 536_870_888;

#[derive(Clone, Copy)]
pub enum StringUnit {
    Bytes,
    Utf16,
}

impl StringUnit {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns held(prefix + count * width, self)))]
    pub fn extend(self, prefix: usize, count: u64, width: usize) -> Option<u32> {
        let total = count
            .checked_mul(width as u64)?
            .checked_add(prefix as u64)?;
        let limit = match self {
            Self::Bytes => u32::MAX / 4,
            Self::Utf16 => MAX_STRING_UNITS,
        };
        if total > limit as u64 {
            return None;
        }
        Some(total as u32)
    }
}

/// Slot representations passed to the runtime by generated code.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum Elements {
    /// Opaque f64, boolean or integer.
    Scalar = 0,
    /// A traced pointer in the low word.
    References = 1,
}

/// The largest allocation fits a signed pointer offset after either allocator adds metadata.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures dense(out, 0)))]
pub fn dense_lengths() -> Interval {
    let bytes = i32::MAX as u32 / ALLOCATION_PAGE * ALLOCATION_PAGE - ALLOCATION_HEADER;
    Interval {
        lower: 0,
        upper: (bytes / SLOT) as i128,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures dense(out, 1)))]
pub fn dense_indices() -> Interval {
    Interval {
        lower: 0,
        upper: dense_lengths().upper - 1,
    }
}

pub fn byte_lengths() -> Interval {
    Interval {
        lower: 0,
        upper: i32::MAX as i128,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(n) => length <= n && stored(n as int) && (stored(2 * current) ==> 2 * current <= n), None => !stored(length as int) }))]
pub fn dense_capacity(current: u32, length: u32) -> Option<u32> {
    let limit = dense_lengths().upper as u32;
    if length > limit {
        return None;
    }
    Some(length.max(current.saturating_mul(2).min(limit)))
}

/// The shortest length covering every present slot and the retained array tail.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |i: u32| i < width ==> #[trigger] _present.requires((i,)) && !(_present.ensures((i,), true) && _present.ensures((i,), false)),
    ensures tail <= out, out > tail ==> out <= width && _present.ensures(((out - 1) as u32,), true),
        forall |i: u32| out <= i < width ==> !#[trigger] _present.ensures((i,), true)))]
pub fn tuple_length(width: u32, tail: u32, _present: impl Fn(u32) -> bool) -> u32 {
    width.max(tail)
}

/// An overwrite keeps the prefix, an append grows it once, and a gap needs a property.
#[cfg_attr(verus_keep_ghost, verus_spec(returns if index > end || index == u32::MAX { None } else if index == end { Some((end + 1) as u32) } else { Some(end) }))]
pub fn length_after_write(end: u32, index: u32) -> Option<u32> {
    if index > end {
        return None;
    }
    Some(end.max(index.checked_add(1)?))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Repr {
    F64,
    Bool,
    Ref,
    Boxed,
    Integer(Integer),
}

pub enum Sentinel {
    FloatBits(u64),
    Word(i32),
}

impl Sentinel {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.payload()))]
    pub fn payload(self) -> u64 {
        match self {
            Self::FloatBits(bits) => bits,
            Self::Word(word) => word as u64,
        }
    }
}

pub const COPY_ROOT: i32 = 0;
pub const COPY_FIELD: i32 = 1;
pub const COPY_ELEMENT: i32 = 2;

/// JSON numbers have one zero. Nonfinite binary64 values become null.
#[cfg_attr(verus_keep_ghost, verus_spec(returns (if bits == 0x8000_0000_0000_0000 { Some(0u64) } else if bits % 0x8000_0000_0000_0000 < 0x7ff0_0000_0000_0000 { Some(bits) } else { None })))]
pub fn json_float(bits: u64) -> Option<u64> {
    match bits % 0x8000_0000_0000_0000 {
        0 => Some(0),
        0x7ff0_0000_0000_0000.. => None,
        _ => Some(bits),
    }
}

impl Repr {
    pub const VALUE_UNION: Self = Self::Boxed;

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self is Boxed || self is F64 && optional))]
    pub fn marks_numbers(self, optional: bool) -> bool {
        match self {
            Self::F64 => optional,
            Self::Boxed => true,
            Self::Ref | Self::Bool | Self::Integer(_) => false,
        }
    }
}

impl Repr {
    /// Whether this storage can represent every integer in the source domain exactly.
    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self { Self::Integer(target) => domain.limits().le(target.limits()), Self::F64 => domain.limits().le(doubles()), _ => false }))]
    pub fn holds(self, domain: Integer) -> bool {
        match self {
            Self::Integer(target) => domain.limits().is_subset_of(target.limits()),
            Self::F64 => domain.limits().is_subset_of(Interval::CONSECUTIVE_DOUBLES),
            Self::Ref | Self::Bool | Self::Boxed => false,
        }
    }
}

pub const NUMBER_HEAD: u32 = 0;
pub const FIRST_HEAD: u32 = 0x7ff0_0001;
pub const HEADS: u32 = 4;

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns member_head(class)))]
pub fn member_head(class: crate::json::ValueClass) -> Option<u32> {
    use crate::json::ValueClass;
    match class {
        ValueClass::Number => Some(NUMBER_HEAD),
        ValueClass::Boolean => Some(FIRST_HEAD),
        ValueClass::String => Some(FIRST_HEAD + 1),
        ValueClass::BigInt => Some(FIRST_HEAD + 2),
        ValueClass::Object => Some(FIRST_HEAD + 3),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires head == NUMBER_HEAD || payload <= u32::MAX, returns packed(head, payload)))]
pub fn boxed_word(head: u32, payload: u64) -> u64 {
    head as u64 * 0x1_0000_0000 + payload
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns word_head(word)))]
pub fn word_head(word: u64) -> u32 {
    (word / 0x1_0000_0000) as u32
}

pub const UNDEFINED_BITS: u64 = 0x7ff0_0000_0000_0001;
pub const UNDEFINED_BOOL: i32 = 2;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Absent {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns encoded(self, position)))]
    pub fn serialized(self, position: i32) -> Option<Self> {
        match (self.class(), position) {
            (crate::json::ValueClass::Null, _) | (_, COPY_ELEMENT) => Some(Self::Null),
            (_, COPY_FIELD) => Some(Self::Omitted),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns Self::from_offset(offset)))]
    pub fn from_offset(offset: u64) -> Option<Self> {
        match offset {
            0 => Some(Self::Undefined),
            1 => Some(Self::Null),
            2 => Some(Self::Omitted),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |a: Self| (out == Some(a)) == #[trigger] a.stored(repr, bits)))]
    pub(super) fn decode(repr: Repr, bits: u64) -> Option<Self> {
        let base = Self::Undefined.bits(repr)?.payload();
        Self::from_offset(bits.wrapping_sub(base))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.bits(repr)))]
    pub fn bits(self, repr: Repr) -> Option<Sentinel> {
        match repr {
            Repr::F64 | Repr::Boxed => Some(Sentinel::FloatBits(UNDEFINED_BITS + self as u64)),
            Repr::Bool => Some(Sentinel::Word(UNDEFINED_BOOL + self as i32)),
            Repr::Ref => Some(Sentinel::Word(self as i32)),
            Repr::Integer(_) => None,
        }
    }
}
