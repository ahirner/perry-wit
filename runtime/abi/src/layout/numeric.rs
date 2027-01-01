use crate::join::Monotone;

macro_rules! integers {
    ($($ud:ident, $sd:ident => $unsigned:ident, $int:ident);+ $(;)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(u8)]
        pub enum Integer { $($unsigned, $int,)+ }

        impl Integer {
            pub fn new(bits: u32, signed: bool) -> Option<Self> {
                match bits {
                    $($ud::BITS => Some(if signed { Self::$int } else { Self::$unsigned }),)+
                    _ => None,
                }
            }

            pub fn bits(self) -> u32 {
                match self { $(Self::$unsigned | Self::$int => $ud::BITS,)+ }
            }

            pub fn shift_counts(self) -> Interval {
                Interval::up_to(self.bits() as i128 - 1)
            }

            pub fn signed(self) -> bool {
                matches!(self, $(Self::$int)|+)
            }

            pub fn limits(self) -> Interval {
                match self {
                    $(Self::$unsigned => Interval { lower: 0, upper: $ud::MAX as i128 },
                      Self::$int => Interval { lower: $sd::MIN as i128, upper: $sd::MAX as i128 },)+
                }
            }

            pub fn register(self) -> Self {
                if self.bits() >= 32 {
                    self
                } else if self.signed() {
                    Self::I32
                } else {
                    Self::U32
                }
            }
        }

        impl Interval {
            /// The narrowest matching integer and the largest interval preserving all matches.
            pub fn coverage(self) -> (Option<Integer>, Self) {
                $(
                    let unsigned = Integer::$unsigned.limits();
                    let signed = Integer::$int.limits();
                    match (self.is_subset_of(unsigned), self.is_subset_of(signed)) {
                        (true, true) => {
                            let both = Self { lower: unsigned.lower, upper: signed.upper };
                            return (Some(Integer::$unsigned), both);
                        }
                        (true, false) => return (Some(Integer::$unsigned), unsigned),
                        (false, true) => return (Some(Integer::$int), signed),
                        _ => {}
                    }
                )+
                (None, Interval::FULL)
            }
        }
    }
}

integers! {
    u8, i8 => U8, I8;
    u16, i16 => U16, I16;
    u32, i32 => U32, I32;
    u64, i64 => U64, I64;
}

/// A number may be read as a double by one candidate and an exact integer by another.
#[repr(u32)]
#[derive(Clone, Copy)]
pub enum IntegerToken {
    Live,
    Invalid,
    Exact { negative: bool, magnitude: u64 },
}

impl IntegerToken {
    pub fn bits(self, signed: bool) -> Option<u64> {
        match self {
            Self::Exact {
                negative: true,
                magnitude,
            } if magnitude != 0 => {
                if signed && magnitude <= 0x8000_0000_0000_0000 {
                    Some(0u64.wrapping_sub(magnitude))
                } else {
                    None
                }
            }
            Self::Exact { magnitude, .. } if !signed || magnitude <= i64::MAX as u64 => {
                Some(magnitude)
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lower: i128,
    pub upper: i128,
}

impl Interval {
    pub const FULL: Self = Self {
        lower: i128::MIN,
        upper: i128::MAX,
    };
    /// Every integer in [-2^53, 2^53] is exactly representable in an f64.
    pub const CONSECUTIVE_DOUBLES: Self = Self {
        lower: -9_007_199_254_740_992,
        upper: 9_007_199_254_740_992,
    };

    pub fn include(self, domain: Integer) -> Option<Integer> {
        self.join(domain.limits()).coverage().0
    }

    pub fn register(self, domain: Integer) -> Option<Integer> {
        match (self.include(domain), self.include(Integer::I64)) {
            (Some(register), _) | (None, Some(register)) => Some(register),
            (None, None) => self.include(Integer::U64),
        }
    }

    pub fn up_to(upper: i128) -> Self {
        Self { lower: 0, upper }
    }

    pub fn compare(self, rhs: Self, less: bool, equal: bool, greater: bool) -> Option<bool> {
        if self.upper < rhs.lower {
            return Some(less);
        }
        if self.lower > rhs.upper {
            return Some(greater);
        }
        let first = if self.lower < rhs.upper { less } else { equal };
        let last = if self.upper > rhs.lower {
            greater
        } else {
            equal
        };
        if first == equal && equal == last {
            Some(equal)
        } else {
            None
        }
    }

    pub fn point(value: i128) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }
}

impl Monotone for Interval {
    fn join(self, other: Self) -> Self {
        Self {
            lower: self.lower.min(other.lower),
            upper: self.upper.max(other.upper),
        }
    }
}

/// Wrapping arithmetic may carry the bits of a negative value in U64.
/// Use exact_common for observed values.
impl crate::join::Monotone for Integer {
    fn join(self, other: Self) -> Self {
        self.exact_common(other).unwrap_or(Self::U64)
    }
}

impl Integer {
    pub fn normalize(self, bits: u64) -> u64 {
        let shift = 64 - self.bits();
        let high = bits << shift;
        if self.signed() {
            ((high as i64) >> shift) as u64
        } else {
            high >> shift
        }
    }
    pub fn exact_common(self, other: Self) -> Option<Self> {
        self.limits().include(other)
    }
}
