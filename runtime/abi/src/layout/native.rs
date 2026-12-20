use super::numeric::{self, Integer};
use crate::json::Absent;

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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.payload()))]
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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self { Self::Null => numeric::NULL, Self::Undefined => numeric::UNDEFINED, Self::Omitted => numeric::OMITTED }))]
    pub const fn tag(self) -> i32 {
        numeric::UNDEFINED + self as i32
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |a: Self| out == Some(a) <==> tag as int == numeric::UNDEFINED + a as int))]
    pub fn from_tag(tag: i32) -> Option<Self> {
        if tag < numeric::UNDEFINED {
            None
        } else {
            Self::from_offset((tag - numeric::UNDEFINED) as u64)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |a: Self| out == Some(a) <==> offset == a as u64))]
    fn from_offset(offset: u64) -> Option<Self> {
        match offset {
            0 => Some(Self::Undefined),
            1 => Some(Self::Null),
            2 => Some(Self::Omitted),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures forall |a: Self| (out == Some(a)) == match a.bits(repr) {
            Some(Sentinel::Tag(t)) => tag == t, Some(s) => bits == s.payload(), None => false,
        },
    ))]
    pub(super) fn decode(repr: Repr, bits: u64, tag: i32) -> Option<Self> {
        match Self::Undefined.bits(repr)? {
            Sentinel::Tag(_) => Self::from_tag(tag),
            base => Self::from_offset(bits.wrapping_sub(base.payload())),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.is_some() == !(repr is Integer), returns self.bits(repr)))]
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
