macro_rules! tags {
    ($($name:ident = $value:literal as $raw:ident),+;
        $($ud:ident, $sd:ident => $unsigned:ident = $u:literal, $signed:ident = $s:literal as $int:ident);+ $(;)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(i32)]
        pub enum Tag {
            $($name = $value,)+
            $($unsigned = $u, $signed = $s,)+
        }
        $(
            #[cfg_attr(verus_keep_ghost, verus_spec)]
            pub const $raw: i32 = $value;
        )+
        $(pub const $unsigned: i32 = $u;
          pub const $signed: i32 = $s;)+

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
        #[cfg_attr(verus_keep_ghost, derive(Structural))]
        #[repr(u8)]
        pub enum Integer { $($unsigned = $u, $int = $s,)+ }

        impl Integer {
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.negative() == (self.range().lower < 0)))]
            pub fn kind(self) -> Tag {
                match self {
                    $(Self::$unsigned => Tag::$unsigned, Self::$int => Tag::$signed,)+
                }
            }

            pub fn new(bits: u32, signed: bool) -> Option<Self> {
                match bits {
                    $($ud::BITS => Some(if signed { Self::$int } else { Self::$unsigned }),)+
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

            #[cfg_attr(verus_keep_ghost, verus_spec(returns self.range()))]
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
            #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.best(out.0), self.maximal(out.1)))]
            pub fn coverage(self) -> (Option<Integer>, Self) {
                $(
                    let unsigned = Integer::$unsigned.limits();
                    let signed = Integer::$int.limits();
                    match (self.within(unsigned), self.within(signed)) {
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

tags! {
    Float = 0 as FLOAT, Signed = 1 as SIGNED, Unsigned = 2 as UNSIGNED,
    Undefined = 3 as UNDEFINED, Null = 4 as NULL, Omitted = 5 as OMITTED;
    u8, i8 => U8 = 6, S8 = 7 as I8;
    u16, i16 => U16 = 8, S16 = 9 as I16;
    u32, i32 => U32 = 10, S32 = 11 as I32;
    u64, i64 => U64 = 12, S64 = 13 as I64;
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lower: i128,
    pub upper: i128,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
        self.hull(domain.limits()).coverage().0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures self.inhabited() && rhs.inhabited() ==>
            forall |b: bool| out == Some(b) <==> (forall |x: i128, y: i128|
                #[trigger] self.contains(x) && #[trigger] rhs.contains(y)
                ==> b == (if x < y { less } else if x == y { equal } else { greater })),
    ))]
    pub fn compare(self, rhs: Self, less: bool, equal: bool, greater: bool) -> Option<bool> {
        if self.upper < rhs.lower {
            return Some(less);
        }
        if self.lower > rhs.upper {
            return Some(greater);
        }
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof! { assert(self.contains(rhs.lower) || rhs.contains(self.lower)); }
        let first = if self.lower < rhs.upper { less } else { equal };
        let last = if self.upper > rhs.lower {
            greater
        } else {
            equal
        };
        crate::join::consensus(&mut [first, equal, last].into_iter(), None).ok()
    }

    pub fn point(value: i128) -> Self {
        Self {
            lower: value,
            upper: value,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.range().span(other.range()).best(out)))]
    pub fn exact_common(self, other: Self) -> Option<Self> {
        self.limits().include(other)
    }

    pub fn unconstrained(self) -> Self {
        if self.signed() { Self::I64 } else { Self::U64 }
    }
}
