macro_rules! tags {
    ($($name:ident = $value:literal as $raw:ident),+;
        $($width:literal => $unsigned:ident = $u:literal, $signed:ident = $s:literal as $int:ident);+ $(;)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[repr(i32)]
        pub enum Tag {
            $($name = $value,)+
            $($unsigned = $u, $signed = $s,)+
        }
        $(pub const $raw: i32 = Tag::$name as i32;)+
        $(pub const $unsigned: i32 = Tag::$unsigned as i32;
          pub const $signed: i32 = Tag::$signed as i32;)+

        impl TryFrom<i32> for Tag {
            type Error = i32;
            fn try_from(tag: i32) -> Result<Self, i32> {
                match tag {
                    $($value => Ok(Self::$name),)+
                    $($u => Ok(Self::$unsigned), $s => Ok(Self::$signed),)+
                    other => Err(other),
                }
            }
        }

        impl Tag {
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures (out == Some(true)) == self.negative()))]
            pub fn integer_signed(self) -> Option<bool> {
                match self {
                    Self::Signed $(| Self::$signed)+ => Some(true),
                    Self::Unsigned $(| Self::$unsigned)+ => Some(false),
                    _ => None,
                }
            }

            pub fn fixed(self) -> Option<Integer> {
                match self {
                    $(Self::$unsigned => Some(Integer::$unsigned), Self::$signed => Some(Integer::$int),)+
                    _ => None,
                }
            }
        }

        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[cfg_attr(verus_keep_ghost, derive(Structural), verus_verify)]
        #[repr(u8)]
        pub enum Integer { $($unsigned = $u, $int = $s,)+ }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl Integer {
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.negative() == (self.range().lower < 0)))]
            pub fn kind(self) -> Tag {
                match self {
                    $(Self::$unsigned => Tag::$unsigned, Self::$int => Tag::$signed,)+
                }
            }

            pub fn new(bits: u32, signed: bool) -> Option<Self> {
                match bits {
                    $($width => Some(if signed { Self::$int } else { Self::$unsigned }),)+
                    _ => None,
                }
            }

            #[cfg_attr(verus_keep_ghost, verus_spec(returns self.domain().0))]
            pub fn bits(self) -> u32 {
                8 << ((self as u8 - Self::U8 as u8) / 2)
            }

            #[cfg_attr(verus_keep_ghost, verus_spec(returns (self.range().lower < 0)))]
            pub fn signed(self) -> bool {
                matches!(self.kind().integer_signed(), Some(true))
            }

            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures bounds.best(out)))]
            pub fn covering(bounds: Interval) -> Option<Self> {
                $(
                    let candidate = if bounds.lower < 0 { Self::$int } else { Self::$unsigned };
                    if bounds.within(candidate.limits()) {
                        return Some(candidate);
                    }
                )+
                None
            }
        }
    }
}

tags! {
    Float = 0 as FLOAT, Signed = 1 as SIGNED, Unsigned = 2 as UNSIGNED,
    Undefined = 3 as UNDEFINED, Null = 4 as NULL, Omitted = 5 as OMITTED;
    8 => U8 = 6, S8 = 7 as I8;
    16 => U16 = 8, S16 = 9 as I16;
    32 => U32 = 10, S32 = 11 as I32;
    64 => U64 = 12, S64 = 13 as I64;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    pub const CONSECUTIVE_DOUBLES: Self = Self {
        lower: -1 << 53u32,
        upper: 1 << 53u32,
    };

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.span(other)))]
    pub fn hull(self, other: Self) -> Self {
        Self {
            lower: self.lower.min(other.lower),
            upper: self.upper.max(other.upper),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.inside(limits)))]
    pub fn within(self, limits: Self) -> bool {
        self.lower >= limits.lower && self.upper <= limits.upper
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.span(domain.range()).best(out)))]
    pub fn include(self, domain: Integer) -> Option<Integer> {
        let bounds = self.hull(domain.limits());
        Integer::covering(bounds)
    }

    /// Largest interval that preserves every available fixed-width representation.
    pub fn envelope(self) -> Self {
        let Some(domain) = Integer::covering(self) else {
            return Self::FULL;
        };
        let mut limits = domain.limits();
        // Nonnegative values can also fit the signed type of the same width.
        if !domain.signed() && self.upper <= limits.upper / 2 {
            limits.upper /= 2;
        }
        limits
    }

    pub fn point(value: i128) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    /// `Math.abs` over the interval when both endpoint magnitudes are representable.
    pub fn checked_abs(self) -> Option<Self> {
        let (lower, upper) = (self.lower.checked_abs()?, self.upper.checked_abs()?);
        Some(Self {
            lower: if self.lower <= 0 && self.upper >= 0 {
                0
            } else {
                lower.min(upper)
            },
            upper: lower.max(upper),
        })
    }

    /// `Math.min` (`max: false`) or `Math.max` of values from both intervals.
    pub fn extreme(self, other: Self, max: bool) -> Self {
        let pick = |a: i128, b: i128| if max { a.max(b) } else { a.min(b) };
        Self {
            lower: pick(self.lower, other.lower),
            upper: pick(self.upper, other.upper),
        }
    }
}

/// Wrapping arithmetic may carry the bits of a negative value in U64.
/// Use exact_common for observed values.
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::join::Monotone for Integer {
    fn join(self, other: Self) -> Self {
        self.exact_common(other).unwrap_or(Self::U64)
    }
}

impl Integer {
    pub fn tag(self) -> i32 {
        self.kind() as i32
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.range()))]
    pub fn limits(self) -> Interval {
        let end = 1i128 << (self.bits() - if self.signed() { 1 } else { 0 });
        Interval {
            lower: if self.signed() { -end } else { 0 },
            upper: end - 1,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.range().span(other.range()).best(out)))]
    pub fn exact_common(self, other: Self) -> Option<Self> {
        self.limits().include(other)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn register(self) -> Self {
        if self.bits() >= 32 {
            self
        } else if self.signed() {
            Self::I32
        } else {
            Self::U32
        }
    }

    pub fn unconstrained(self) -> Self {
        if self.signed() { Self::I64 } else { Self::U64 }
    }
}
