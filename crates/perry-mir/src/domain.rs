use crate::{Absence, join::Monotone};

use crate::Primitive;
#[cfg(verus_keep_ghost)]
use crate::join::{Order, least};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Class {
    Scalar(Primitive),
    Record,
    List,
    Callable,
    Promise,
    Variant,
    Tagged,
    Other,
    Dynamic,
    Open,
}

impl Class {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.le(Self::Tagged)))]
    fn taggable(self) -> bool {
        matches!(self, Self::Scalar(_) | Self::Record | Self::Tagged)
    }
}

impl Monotone for Class {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (x, y) if x == y => x,
            (Self::Open, _) | (_, Self::Open) => Self::Open,
            (Self::Scalar(Primitive::Int32), Self::Scalar(Primitive::Number))
            | (Self::Scalar(Primitive::Number), Self::Scalar(Primitive::Int32)) => {
                Self::Scalar(Primitive::Number)
            }
            (a, b) if a.taggable() && b.taggable() => Self::Tagged,
            _ => Self::Dynamic,
        }
    }
}

/// A refinement names a literal or layout in the producer's immutable table.
/// Object identity belongs to the access relation, independent of layout.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub struct Bound {
    pub class: Class,
    pub refinement: Option<u32>,
}

impl Monotone for Bound {
    fn join(self, other: Self) -> Self {
        Self {
            class: self.class.join(other.class),
            refinement: if self.refinement == other.refinement {
                self.refinement
            } else {
                None
            },
        }
    }
}

/// A missing property is observable through membership even when reading it
/// produces the same value as reading an explicit undefined.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub struct Values {
    pub present: Option<Bound>,
    pub absent: Option<Absence>,
    pub missing: bool,
}

impl Monotone for Values {
    fn join(self, other: Self) -> Self {
        Self {
            present: self.present.join(other.present),
            absent: self.absent.join(other.absent),
            missing: self.missing || other.missing,
        }
    }
}

impl Values {
    pub const EMPTY: Self = Self {
        present: None,
        absent: None,
        missing: false,
    };
    pub const UNKNOWN: Self = Self {
        present: Some(Bound {
            class: Class::Open,
            refinement: None,
        }),
        absent: Some(Absence::Both),
        missing: true,
    };

    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures
        !r.missing,r.present==self.present,
        forall |u:Option<Absence>| #[trigger] r.absent.le(u) <==>
            self.absent.le(u) && (self.missing ==> Some(Absence::Undefined).le(u))))]
    pub fn read(self) -> Self {
        let absent = if self.missing {
            self.absent.join(Some(Absence::Undefined))
        } else {
            self.absent
        };
        Self {
            absent,
            missing: false,
            ..self
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures self.le(r),incoming.le(r),
        growing ==> r==Self::UNKNOWN,!growing ==> least(self,incoming,r)))]
    pub fn extend(self, incoming: Self, growing: bool) -> Self {
        if growing {
            Self::UNKNOWN
        } else {
            self.join(incoming)
        }
    }
}

/// IEEE binary64 can use an i32 register exactly when its significand has no
/// fractional bits at this exponent. Negative zero must retain its sign.
#[cfg_attr(verus_keep_ghost, verus_spec(ok=>ensures ok == integral(bits)))]
pub fn fits_i32(bits: u64) -> bool {
    let exponent = (bits >> 52) & 0x7ff;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        assert(1023 <= exponent < 1054 ==> (
            (bits >> ((1075u64-exponent) as u64)) << ((1075u64-exponent) as u64) == bits
            <==> (bits & (((1u64 << ((1075u64-exponent) as u64))-1u64) as u64)) == 0)) by(bit_vector);
    }
    bits == 0
        || bits == 0xc1e0_0000_0000_0000
        || (exponent >= 1023
            && exponent < 1054
            && (bits >> (1075 - exponent)) << (1075 - exponent) == bits)
}
