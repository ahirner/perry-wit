use super::numeric::{Integer, Interval};
use crate::join::Monotone;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Feedback {
    Impossible,
    Possible,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Range {
    #[default]
    Bottom,
    Bounds(Interval),
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operator {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Below,
    Above,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Precision {
    Double,
    Exact,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObservedBits {
    All,
    Low,
}

fn is_open_end(end: i128) -> bool {
    end == i128::MIN || end == i128::MAX
}

impl Operator {
    pub fn yields_integers(self, precision: Precision) -> bool {
        precision == Precision::Exact
            || matches!(self, Self::Add | Self::Sub | Self::Mul | Self::Rem)
    }

    fn corner(self, x: i128, y: i128) -> Option<Interval> {
        let end = match self {
            Self::Add => sum(x, y)?,
            Self::Sub => sum(x, negate(y))?,
            Self::Mul => product(x, y)?,
            Self::Div if !is_open_end(x) && y >= 1 => {
                if y == i128::MAX {
                    0
                } else {
                    x / y
                }
            }
            Self::Rem if !is_open_end(x) && y >= 1 => {
                let upper = if y == i128::MAX { y } else { y - 1 };
                let lower = negate(upper);
                return Some(Interval {
                    lower: x.max(lower).min(0),
                    upper: x.min(upper).max(0),
                });
            }
            Self::Shl if !is_open_end(x) && y >= 0 => {
                if x == 0 {
                    0
                } else {
                    product(x, power(y))?
                }
            }
            Self::Shr if !is_open_end(x) && y >= 0 => x.checked_div_euclid(power(y))?,
            _ => return None,
        };
        Some(Interval::point(end))
    }

    fn hull(self, a: Interval, b: Interval) -> Option<Interval> {
        let (low, high) = (
            self.corner(a.lower, b.lower)?,
            self.corner(a.upper, b.upper)?,
        );
        let (rise, fall) = (
            self.corner(a.lower, b.upper)?,
            self.corner(a.upper, b.lower)?,
        );
        Some(low.join(high).join(rise.join(fall)))
    }

    pub fn image(self, a: Interval, b: Interval) -> Option<Interval> {
        if matches!(self, Self::And | Self::Or | Self::Xor) {
            return Some(self.bits(a, b));
        }
        match self.hull(a.opened(), b.opened()) {
            Some(Interval::FULL) => None,
            hull => hull,
        }
    }

    fn bits(self, a: Interval, b: Interval) -> Interval {
        let lower = a.lower.min(b.lower);
        let any = filled(a.upper.max(b.upper).max(-1 - lower));
        match (self, a.lower < 0, b.lower < 0) {
            (Self::And, false, false) => Interval::up_to(a.upper.min(b.upper)),
            (Self::And, false, true) => Interval::up_to(a.upper),
            (Self::And, true, false) => Interval::up_to(b.upper),
            (_, false, false) => Interval::up_to(any),
            _ => Interval {
                lower: -1 - any,
                upper: any,
            },
        }
    }

    pub fn register(
        self,
        lhs: Range,
        rhs: Range,
        domain: Integer,
        precision: Precision,
        observed: ObservedBits,
    ) -> Option<Integer> {
        let (lhs, rhs) = (lhs.integers(precision), rhs.integers(precision));
        let results = lhs.exact(self, rhs);
        if results == Range::Bottom {
            return Some(domain);
        }
        let shifts = matches!(self, Self::Shl | Self::Shr);
        let domain = if !shifts || rhs.is_subset_of(Range::Bounds(domain.shift_counts())) {
            domain
        } else if rhs.is_subset_of(Range::Bounds(Integer::I64.shift_counts())) {
            Integer::I64
        } else {
            return None;
        };
        let reads_high = matches!(self, Self::Div | Self::Rem | Self::Shr);
        let keeps_low_bits = observed == ObservedBits::Low && !reads_high;
        if keeps_low_bits && precision == Precision::Exact {
            return Some(domain);
        }
        let result = results.interval()?;
        let operands = lhs.interval()?.join(rhs.interval()?);
        let held = if reads_high { operands } else { result };
        if precision == Precision::Exact {
            return held.register(domain);
        }
        if !held.is_subset_of(Interval::CONSECUTIVE_DOUBLES)
            || observed == ObservedBits::All && self.may_return_negative_zero(lhs, rhs)
        {
            return None;
        }
        if !keeps_low_bits {
            operands.join(held).register(domain)
        } else if domain.bits() < 64 {
            Some(domain)
        } else {
            operands.register(domain)
        }
    }

    pub fn rise(self, lhs: Range, rhs: Range) -> Option<i128> {
        match (self, lhs, rhs) {
            (_, Range::Bottom, _) | (_, _, Range::Bottom) => Some(0),
            (Self::Add, _, Range::Bounds(added)) if added.upper < i128::MAX => Some(added.upper),
            (Self::Sub, _, Range::Bounds(taken)) if taken.lower > i128::MIN => Some(-taken.lower),
            (Self::And, Range::Bounds(held), _) if held.lower >= 0 => Some(0),
            (_, Range::Bounds(held), Range::Bounds(by))
                if held.lower >= 0
                    && (matches!(self, Self::Div | Self::Rem) && by.lower >= 1
                        || self == Self::Shr && by.lower >= 0) =>
            {
                Some(0)
            }
            _ => None,
        }
    }

    pub fn read_bits(
        self,
        operand: Operand,
        other: Range,
        observed: Option<Integer>,
    ) -> Option<Integer> {
        let mask = match (self, other) {
            (Self::And, Range::Bounds(mask)) if mask.lower >= 0 => mask.coverage().0,
            _ => None,
        };
        let kept = match (self, operand) {
            (Self::Div | Self::Rem | Self::Shr, _) | (Self::Shl, Operand::Right) => None,
            _ => observed,
        };
        match (mask, kept) {
            (Some(mask), Some(kept)) if kept.bits() < mask.bits() => Some(kept),
            (Some(mask), _) => Some(mask),
            _ => kept,
        }
    }

    pub fn may_return_negative_zero(self, lhs: Range, rhs: Range) -> bool {
        match (
            self,
            lhs.integers(Precision::Exact),
            rhs.integers(Precision::Exact),
        ) {
            (Self::Mul, Range::Bounds(a), Range::Bounds(b)) => {
                a.lower < 0 && b.lower <= 0 && b.upper >= 0
                    || b.lower < 0 && a.lower <= 0 && a.upper >= 0
            }
            (Self::Rem, Range::Bounds(a), Range::Bounds(_)) => a.lower < 0,
            _ => false,
        }
    }
}

fn sum(x: i128, y: i128) -> Option<i128> {
    match (is_open_end(x), is_open_end(y)) {
        (true, true) if x != y => None,
        (true, _) => Some(x),
        (_, true) => Some(y),
        _ => Some(match x.checked_add(y) {
            Some(sum) => sum,
            None if x < 0 => i128::MIN,
            None => i128::MAX,
        }),
    }
}

fn power(y: i128) -> i128 {
    if y >= 127 {
        i128::MAX
    } else {
        (1u128 << y) as i128
    }
}

pub(super) fn filled(v: i128) -> i128 {
    i128::MAX >> ((v.max(0) as u128).leading_zeros() - 1)
}

fn negate(end: i128) -> i128 {
    match end {
        i128::MIN => i128::MAX,
        i128::MAX => i128::MIN,
        end => -end,
    }
}

fn product(x: i128, y: i128) -> Option<i128> {
    match (is_open_end(x) || is_open_end(y), x == 0 || y == 0) {
        (true, true) => None,
        (false, true) => Some(0),
        (is_open, false) => match x.checked_mul(y) {
            Some(product) if !is_open => Some(product),
            _ if (x < 0) == (y < 0) => Some(i128::MAX),
            _ => Some(i128::MIN),
        },
    }
}

impl Interval {
    fn opened(self) -> Self {
        Self {
            lower: if self.lower <= -i128::MAX {
                i128::MIN
            } else {
                self.lower.min(i128::MAX - 1)
            },
            upper: self.upper.max(1 - i128::MAX),
        }
    }
}

impl Range {
    pub fn point(value: i128) -> Self {
        Self::Bounds(Interval::point(value))
    }

    pub fn interval(self) -> Option<Interval> {
        match self {
            Self::Bounds(interval) => Some(interval),
            Self::Bottom | Self::Unknown => None,
        }
    }

    pub fn intersect(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, _) | (_, Self::Bottom) => Self::Bottom,
            (Self::Unknown, range) | (range, Self::Unknown) => range,
            (Self::Bounds(a), Self::Bounds(b)) => {
                let lower = if a.lower < b.lower { b.lower } else { a.lower };
                let upper = if a.upper < b.upper { a.upper } else { b.upper };
                if lower <= upper {
                    Self::Bounds(Interval { lower, upper })
                } else {
                    Self::Bottom
                }
            }
        }
    }

    pub fn fits(self, domain: Integer) -> bool {
        self.is_subset_of(Self::Bounds(domain.limits()))
    }

    pub fn fits_exact_number(self) -> bool {
        self.is_subset_of(Self::Bounds(Interval::CONSECUTIVE_DOUBLES))
    }

    pub fn of(domain: Option<Integer>) -> Self {
        Self::Unknown.clamp(domain)
    }

    pub fn clamp(self, domain: Option<Integer>) -> Self {
        match domain {
            Some(width) => self.held_by(width.limits()),
            None => self,
        }
    }

    pub fn or_truncated(self, register: Integer) -> Self {
        self.join(Self::Bounds(register.limits()))
    }

    fn held_by(self, limits: Interval) -> Self {
        let limits = Self::Bounds(limits);
        if self.is_subset_of(limits) {
            self
        } else {
            limits
        }
    }

    fn exact(self, operator: Operator, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Bottom, _) | (_, Self::Bottom) => Self::Bottom,
            (Self::Bounds(a), Self::Bounds(b)) => match operator.image(a, b) {
                Some(image) => Self::Bounds(image),
                None => Self::Unknown,
            },
            _ => Self::Unknown,
        }
    }

    pub fn integers(self, precision: Precision) -> Self {
        match (self, precision) {
            (Self::Unknown, Precision::Exact) => Self::Bounds(Interval::FULL),
            _ => self,
        }
    }

    pub fn combine(self, operator: Operator, rhs: Self, precision: Precision) -> Self {
        let exact = self
            .integers(precision)
            .exact(operator, rhs.integers(precision));
        match precision {
            Precision::Double => exact.rounded_to_double(),
            Precision::Exact => exact,
        }
    }

    pub fn extreme(self, other: Self, greatest: bool) -> Self {
        match (self, other) {
            (Self::Bottom, _) | (_, Self::Bottom) => Self::Bottom,
            (Self::Bounds(a), Self::Bounds(b)) if greatest => Self::Bounds(Interval {
                lower: a.lower.max(b.lower),
                upper: a.upper.max(b.upper),
            }),
            (Self::Bounds(a), Self::Bounds(b)) => Self::Bounds(Interval {
                lower: a.lower.min(b.lower),
                upper: a.upper.min(b.upper),
            }),
            _ => Self::Unknown,
        }
    }

    pub fn register(self, domain: Integer) -> Option<Integer> {
        match self {
            Self::Bottom => Some(domain),
            Self::Bounds(held) => held.register(domain),
            Self::Unknown => None,
        }
    }

    pub fn combine_words(self, operator: Operator, rhs: Self, word: Integer) -> Self {
        let limits = word.limits();
        let left = self.held_by(limits);
        let right = if matches!(operator, Operator::Shl | Operator::Shr) {
            rhs.held_by(word.shift_counts())
        } else {
            rhs.held_by(limits)
        };
        let exact = left.exact(operator, right);
        exact.held_by(limits)
    }

    /// The values on one side of some value of `bound`.
    pub fn beside(self, bound: Self, side: Side, strict: bool) -> Self {
        let bound = match (self, bound) {
            (Self::Bounds(_), Self::Bounds(bound)) => bound,
            (Self::Bounds(_), Self::Bottom) => return Self::Bottom,
            _ => return self,
        };
        let end = match side {
            Side::Below => bound.upper,
            Side::Above => bound.lower,
        };
        let gap = (strict && !is_open_end(end)) as i128;
        self.intersect(Self::Bounds(match side {
            Side::Below => Interval {
                lower: i128::MIN,
                upper: end - gap,
            },
            Side::Above => Interval {
                lower: end + gap,
                upper: i128::MAX,
            },
        }))
    }

    fn rounded_to_double(self) -> Self {
        let Self::Bounds(Interval { lower, upper }) = self else {
            return self;
        };
        let exact = Interval::CONSECUTIVE_DOUBLES;
        Self::Bounds(Interval {
            lower: if lower < exact.lower {
                i128::MIN
            } else if lower > exact.upper {
                exact.upper
            } else {
                lower
            },
            upper: if upper > exact.upper {
                i128::MAX
            } else if upper < exact.lower {
                exact.lower
            } else {
                upper
            },
        })
    }

    pub fn widen(self, next: Self, feedback: Feedback) -> Self {
        match (self, self.join(next)) {
            (Self::Bounds(old), Self::Bounds(joined)) if feedback == Feedback::Possible => {
                let limits = joined.coverage().1;
                Self::Bounds(Interval {
                    lower: if joined.lower < old.lower {
                        limits.lower
                    } else {
                        joined.lower
                    },
                    upper: if joined.upper > old.upper {
                        limits.upper
                    } else {
                        joined.upper
                    },
                })
            }
            (_, joined) => joined,
        }
    }
}

impl Monotone for Range {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Bounds(a), Self::Bounds(b)) => Self::Bounds(a.join(b)),
            _ => Self::Unknown,
        }
    }
}
