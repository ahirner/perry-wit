use crate::{Absence, join::Monotone};

#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    Boolean,
    Int32,
    Number,
    String,
    BigInt,
    Record,
    List,
    Callable,
    Promise,
    Variant,
    Other,
    Dynamic,
    Open,
}

impl Monotone for Class {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (x, y) if x == y => x,
            (Self::Open, _) | (_, Self::Open) => Self::Open,
            (Self::Int32, Self::Number) | (Self::Number, Self::Int32) => Self::Number,
            _ => Self::Dynamic,
        }
    }
}

/// A refinement names a literal or layout in the producer's immutable table.
/// Object identity belongs to the access relation, independent of layout.
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    Pending,
    Direct,
    Guard,
    Validate,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Boundary {
    Guest,
    Wit,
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.reads(out)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.le(out), incoming.le(out), if growing { forall |v:Self| v.le(out) } else { least(self,incoming,out) }))]
    pub fn extend(self, incoming: Self, growing: bool) -> Self {
        if growing {
            Self::UNKNOWN
        } else {
            self.join(incoming)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.permits(request,boundary,out)))]
    pub fn access(self, request: Self, boundary: Boundary) -> Access {
        if self == Self::EMPTY {
            Access::Pending
        } else if matches!(boundary, Boundary::Wit) {
            Access::Validate
        } else if self.is_subset_of(request) {
            Access::Direct
        } else {
            Access::Guard
        }
    }
}

/// IEEE binary64 can use an i32 register exactly when its significand has no
/// fractional bits at this exponent. Negative zero must retain its sign.
#[cfg_attr(verus_keep_ghost, verus_spec(returns exact_i32(bits)))]
pub fn fits_i32(bits: u64) -> bool {
    let exponent = (bits >> 52) & 0x7ff;
    bits == 0
        || bits == 0xc1e0_0000_0000_0000
        || (exponent >= 1023
            && exponent < 1054
            && (bits >> (1075 - exponent)) << (1075 - exponent) == bits)
}
