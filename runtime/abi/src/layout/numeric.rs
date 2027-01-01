use crate::join::Monotone;

macro_rules! integers {
    ($($ud:ident, $sd:ident => $unsigned:ident, $int:ident);+ $(;)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(u8)]
        #[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
        pub enum Integer { $($unsigned, $int,)+ }

        impl Integer {
            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns Self::new(bits, signed)))]
            pub fn new(bits: u32, signed: bool) -> Option<Self> {
                match bits {
                    $($ud::BITS => Some(if signed { Self::$int } else { Self::$unsigned }),)+
                    _ => None,
                }
            }

            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.bits()))]
            pub fn bits(self) -> u32 {
                match self { $(Self::$unsigned | Self::$int => $ud::BITS,)+ }
            }

            #[cfg_attr(verus_keep_ghost, verus_spec(returns (Interval { lower: 0i128, upper: (self.bits() - 1) as i128 })))]
            pub fn shift_counts(self) -> Interval {
                Interval::up_to(self.bits() as i128 - 1)
            }

            #[cfg_attr(verus_keep_ghost, verus_spec(returns self.limits().lower < 0))]
            pub fn signed(self) -> bool {
                matches!(self, $(Self::$int)|+)
            }

            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.limits()))]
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
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.narrowest(out.0), self.le(out.1) && is_end(out.1.lower) && is_end(out.1.upper)))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.decoded(signed, out)))]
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
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub struct Interval {
    pub lower: i128,
    pub upper: i128,
}

impl Interval {
    #[cfg_attr(verus_keep_ghost, verus_spec)]
    pub const FULL: Self = Self {
        lower: i128::MIN,
        upper: i128::MAX,
    };
    /// Every integer in [-2^53, 2^53] is exactly representable in an f64.
    #[cfg_attr(verus_keep_ghost, verus_spec)]
    pub const CONSECUTIVE_DOUBLES: Self = Self {
        lower: -9_007_199_254_740_992,
        upper: 9_007_199_254_740_992,
    };

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures exists |j: Interval| #[trigger] least(self, domain.limits(), j) && j.narrowest(out)))]
    pub fn include(self, domain: Integer) -> Option<Integer> {
        self.join(domain.limits()).coverage().0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.le(domain.limits()) ==> out == Some(domain), match out { Some(r) => self.le(r.limits()) && (domain.limits().le(r.limits()) || r.bits() == 64), None => forall |r: Integer| !self.le(#[trigger] r.limits()) }))]
    pub fn register(self, domain: Integer) -> Option<Integer> {
        match (self.include(domain), self.include(Integer::I64)) {
            (Some(register), _) | (None, Some(register)) => Some(register),
            (None, None) => self.include(Integer::U64),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (Self { lower: 0i128, upper })))]
    pub fn up_to(upper: i128) -> Self {
        Self { lower: 0, upper }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.lower <= self.upper, rhs.lower <= rhs.upper, ensures ({
        let decides = |t: bool| (self.lower < rhs.upper ==> less == t) && (self.upper > rhs.lower ==> greater == t) && (self.lower <= rhs.upper && rhs.lower <= self.upper ==> equal == t);
        match out { Some(t) => decides(t), None => !decides(true) && !decides(false) } })))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (Self { lower: value, upper: value })))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures ({
        let held = if self.limits().lower < 0 { out as i64 as int } else { out as int };
        self.limits().lower <= held <= self.limits().upper && out << sub(64, self.bits()) == bits << sub(64, self.bits()) })))]
    pub fn normalize(self, bits: u64) -> u64 {
        let shift = 64 - self.bits();
        let high = bits << shift;
        if self.signed() {
            ((high as i64) >> shift) as u64
        } else {
            high >> shift
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures common(self, other, out)))]
    pub fn exact_common(self, other: Self) -> Option<Self> {
        self.limits().include(other)
    }
}
