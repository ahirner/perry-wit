use super::numeric::{self, Integer, Interval};
use crate::join::Monotone;
use crate::json::Absent;

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SLOT: u32 = 8;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const NUMERIC_SLOT: u32 = 2 * SLOT;

/// Wasm32 heap pages round allocations up after the two-word header.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const ALLOCATION_PAGE: u32 = 1024;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const ALLOCATION_HEADER: u32 = 8;

/// Slot representations passed to the runtime by generated code.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum Elements {
    /// Opaque f64, boolean or integer.
    Scalar = 0,
    /// A traced pointer in the low word.
    References = 1,
    /// A numeric tag and its payload.
    Numeric = 2,
}

impl Elements {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(out => ensures out == if self is Numeric { 16u32 } else { 8u32 }, returns self.stride()))]
    pub fn stride(self) -> u32 {
        match self {
            Self::Scalar | Self::References => SLOT,
            Self::Numeric => NUMERIC_SLOT,
        }
    }

    /// The largest allocation fits a signed pointer offset after either allocator adds metadata.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out.is_some() == numeric::fits_allocation(length * self.stride()),
        out matches Some(n) ==> n >= length && numeric::fits_allocation(n * self.stride()),
    ))]
    pub fn capacity(self, current: u32, length: u32) -> Option<u32> {
        let bytes = i32::MAX as u32 / ALLOCATION_PAGE * ALLOCATION_PAGE - ALLOCATION_HEADER;
        let limit = bytes / self.stride();
        let available = Interval {
            lower: 0,
            upper: limit as i128,
        };
        if !Interval::point(length as i128).is_subset_of(available) {
            return None;
        }
        Some(length.max(current.saturating_mul(2).min(limit)))
    }
}

/// The upper bound on a requested length or last index, before choosing a slot layout.
pub enum ArrayExtent {
    Length(Option<u32>),
    Index(Option<u32>),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ArrayExtent {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.slots()))]
    fn slots(self) -> Option<u32> {
        match self {
            Self::Length(n) => n,
            Self::Index(Some(i)) if i < u32::MAX => Some(i + 1),
            Self::Index(_) => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == match self {
        Self::Length(top) => top matches Some(n) && numeric::fits_allocation(n * 16),
        Self::Index(top) => top matches Some(i) && numeric::fits_allocation((i + 1) * 16),
    }))]
    pub fn dense(self) -> bool {
        matches!(self.slots(), Some(n) if Elements::Numeric.capacity(0, n).is_some())
    }

    /// An overwrite keeps the prefix, an append grows it once, and a gap needs a property.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out.is_some() == (index <= end && index < u32::MAX),
        out matches Some(n) ==> n == if index == end { end + 1 } else { end as int },
    ))]
    pub fn after_write(end: u32, index: u32) -> Option<u32> {
        if index > end {
            return None;
        }
        Some(end.max(Self::Index(Some(index)).slots()?))
    }
}

/// A native value occupies one word, or a numeric tag and its payload.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Repr {
    F64,
    Bool,
    Ref,
    Integer(Integer),
    Numeric,
}

pub enum Sentinel {
    FloatBits(u64),
    Word(i32),
    Tag(i32),
}

impl Sentinel {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.payload()))]
    pub fn payload(self) -> u64 {
        match self {
            Self::FloatBits(bits) => bits,
            Self::Word(word) => word as u64,
            Self::Tag(_) => 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const UNDEFINED_BITS: u64 = 0x7ff0_0000_0000_0001;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const UNDEFINED_BOOL: i32 = 2;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Absent {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns match self { Self::Null => numeric::NULL, Self::Undefined => numeric::UNDEFINED, Self::Omitted => numeric::OMITTED }))]
    pub const fn tag(self) -> i32 {
        numeric::UNDEFINED + self as i32
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |a: Self| (out == Some(a)) <==> tag == #[trigger] a.tag()))]
    pub fn from_tag(tag: i32) -> Option<Self> {
        if tag < numeric::UNDEFINED {
            None
        } else {
            Self::from_offset((tag - numeric::UNDEFINED) as u64)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns Self::from_offset(offset)))]
    fn from_offset(offset: u64) -> Option<Self> {
        match offset {
            0 => Some(Self::Undefined),
            1 => Some(Self::Null),
            2 => Some(Self::Omitted),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures forall |a: Self| (out == Some(a)) == match #[trigger] a.bits(repr) {
            Some(Sentinel::Tag(t)) => tag == t, Some(s) => bits == s.payload(), None => false,
        }))]
    pub(super) fn decode(repr: Repr, bits: u64, tag: i32) -> Option<Self> {
        match Self::Undefined.bits(repr)? {
            Sentinel::Tag(_) => Self::from_tag(tag),
            base => Self::from_offset(bits.wrapping_sub(base.payload())),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(out => ensures out.is_some() == !(repr is Integer), returns self.bits(repr)))]
    pub fn bits(self, repr: Repr) -> Option<Sentinel> {
        match repr {
            Repr::F64 => Some(Sentinel::FloatBits(UNDEFINED_BITS + self as u64)),
            Repr::Bool => Some(Sentinel::Word(UNDEFINED_BOOL + self as i32)),
            Repr::Ref => Some(Sentinel::Word(self as i32)),
            Repr::Numeric => Some(Sentinel::Tag(self.tag())),
            Repr::Integer(_) => None,
        }
    }
}
