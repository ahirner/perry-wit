use super::numeric::{Integer, Interval};
use crate::join::Monotone;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Feedback {
    Impossible,
    Possible,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Ends {
    Lengths,
    Registers,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Range {
    #[default]
    Bottom,
    Bounds(Interval),
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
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
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Precision {
    Double,
    Exact,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum ObservedBits {
    All,
    Low,
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns end == floor() || end == ceiling()))]
fn is_open_end(end: i128) -> bool {
    end == i128::MIN || end == i128::MAX
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Operator {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires !self.is_bitwise(), ensures
        out matches Some(i) ==> self.within(x as int, y as int) && around(self, i, x, y) && forall |j: Interval| #[trigger] around(self, j, x, y) ==> i.le(j),
        out is None ==> !self.applies(x as int, y as int)))]
    fn corner(self, x: i128, y: i128) -> Option<Interval> {
        let words = 0 <= x && x <= i32::MAX as i128 && 0 <= y && y <= i32::MAX as i128;
        let (lower, upper) = match self {
            Self::Add => {
                let sum = sum(x, y)?;
                (sum, sum)
            }
            Self::Sub => {
                let sum = sum(x, negate(y))?;
                (sum, sum)
            }
            Self::Mul => {
                let product = product(x, y)?;
                (product, product)
            }
            Self::Div if !is_open_end(x) && y >= 1 => {
                let quotient = if y == i128::MAX { 0 } else { x / y };
                (quotient, quotient)
            }
            Self::Rem if y >= 1 => {
                let upper = if y == i128::MAX { y } else { y - 1 };
                let lower = negate(upper);
                if x < 0 {
                    (if x < lower { lower } else { x }, 0)
                } else {
                    (0, if x < upper { x } else { upper })
                }
            }
            Self::And if words => (0, if x < y { x } else { y }),
            Self::Or if words => (if x < y { y } else { x }, x + y),
            Self::Xor if words => (0, x + y),
            Self::Shr if words && y < 32 => (0, x),
            _ => return None,
        };
        Some(Interval { lower, upper })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires !self.is_bitwise(), ensures
        out matches Some(i) ==> least_around_corners(self, a, b, i) && self.within_corners(a, b),
        out is None ==> !(a.bounded() && b.bounded() && self.within_box(a, b))))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out matches Some(i) ==> covers(i.values(), self.results(a.values(), b.values())) && least_around_results(self, a, b, i) && self.within_box(a, b),
        out is None ==> !self.is_bitwise() && !self.stays_bounded(a, b)))]
    pub fn image(self, a: Interval, b: Interval) -> Option<Interval> {
        match self.hull(a, b) {
            Some(Interval::FULL) => None,
            hull => hull,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.returns_integers(precision), ensures
        out matches Some(r) ==> domain.range().le(r.range()) && self.computed_by(r, lhs, rhs, precision, observed),
        out is None ==> self.exceeds_registers(lhs, rhs, domain, precision, observed) || self.shifts() && domain.width() < 64))]
    pub fn register(
        self,
        lhs: Range,
        rhs: Range,
        domain: Integer,
        precision: Precision,
        observed: ObservedBits,
    ) -> Option<Integer> {
        let results = lhs.exact(self, rhs);
        let divides = matches!(self, Self::Div | Self::Rem);
        let keeps_low_bits = observed == ObservedBits::Low && !divides;
        if results == Range::Bottom || keeps_low_bits && precision == Precision::Exact {
            return Some(domain);
        }
        let held = match (self, lhs, rhs, results) {
            (_, _, _, Range::Bottom | Range::Unknown) => return None,
            (_, Range::Bounds(a), Range::Bounds(b), _) if divides => a.join(b),
            (_, _, _, Range::Bounds(results)) => results,
        };
        if precision == Precision::Double
            && (!held.is_subset_of(Interval::CONSECUTIVE_DOUBLES)
                || observed == ObservedBits::All && self.may_return_negative_zero(lhs, rhs))
        {
            return None;
        }
        if keeps_low_bits {
            Some(domain)
        } else {
            held.include(domain)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires lhs is Bounds, rhs is Bounds, ensures self.returns_negative_zero(lhs, rhs) ==> out, lhs.nonempty() && rhs.nonempty() && out ==> self.returns_negative_zero(lhs, rhs)))]
    fn may_return_negative_zero(self, lhs: Range, rhs: Range) -> bool {
        match (self, lhs, rhs) {
            (Self::Mul, Range::Bounds(a), Range::Bounds(b)) => {
                a.lower < 0 && b.lower <= 0 && b.upper >= 0
                    || b.lower < 0 && a.lower <= 0 && a.upper >= 0
            }
            (Self::Rem, Range::Bounds(a), _) => a.lower < 0,
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(v) ==> v == absorbing_sum(x as int, y as int), out is None ==> !(finite(x as int) && finite(y as int))))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(returns opposite_end(end as int) as i128))]
fn negate(end: i128) -> i128 {
    match end {
        i128::MIN => i128::MAX,
        i128::MAX => i128::MIN,
        end => -end,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(v) ==> v == absorbing_product(x as int, y as int), out is None ==> !(finite(x as int) && finite(y as int))))]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Range {
    #[cfg_attr(verus_keep_ghost, verus_spec)]
    pub const LOWER_ENDS: [i128; 4] = [0, -1, Interval::CONSECUTIVE_DOUBLES.lower, i128::MIN];
    #[cfg_attr(verus_keep_ghost, verus_spec)]
    pub const UPPER_ENDS: [i128; 4] = [
        1 << 26,
        u32::MAX as i128,
        Interval::CONSECUTIVE_DOUBLES.upper,
        i128::MAX,
    ];

    #[cfg_attr(verus_keep_ghost, verus_spec(returns Self::Bounds(Interval { lower: value, upper: value })))]
    pub fn point(value: i128) -> Self {
        Self::Bounds(Interval::point(value))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (match self { Self::Bounds(i) => Some(i), _ => None })))]
    pub fn interval(self) -> Option<Interval> {
        match self {
            Self::Bounds(interval) => Some(interval),
            Self::Bottom | Self::Unknown => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |v: int| #[trigger] out.values()(v) <==> self.values()(v) && other.values()(v)))]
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
            Some(width) if !self.fits(width) => Self::Bounds(width.limits()),
            _ => self,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        covers(out.values(), operator.results(self.values(), rhs.values())),
        out is Bottom ==> self is Bottom || rhs is Bottom,
        out matches Self::Bounds(i) ==> operator.brackets(self, rhs, i),
        out is Unknown ==> !(self is Bottom || rhs is Bottom) && !(self matches Self::Bounds(a) && rhs matches Self::Bounds(b) && (operator.is_bitwise() || operator.stays_bounded(a, b)))))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures covers(out.values(), precision.returned(operator.results(self.values(), rhs.values())))))]
    pub fn combine(self, operator: Operator, rhs: Self, precision: Precision) -> Self {
        let exact = self.exact(operator, rhs);
        match precision {
            Precision::Double => exact.rounded_to_double(),
            Precision::Exact => exact,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires word.width() == 32, operator.shifts() || operator.is_bitwise() || operator is Mul, ensures covers(out.values(), operator.word_results(word, self.values(), rhs.values()))))]
    pub fn combine_words(self, operator: Operator, rhs: Self, word: Integer) -> Self {
        let nonnegative = Self::Bounds(Interval {
            lower: 0,
            upper: i32::MAX as i128,
        });
        let (a, b) = (
            self.is_subset_of(nonnegative),
            rhs.is_subset_of(nonnegative),
        );
        let mask_clears_sign = matches!(operator, Operator::And) && (a || b);
        let left = if a || !mask_clears_sign {
            self
        } else {
            nonnegative
        };
        let right = if b || !mask_clears_sign {
            rhs
        } else {
            nonnegative
        };
        match left.exact(operator, right) {
            Self::Unknown => Self::Bounds(word.limits()),
            range => range,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self is Bounds ==> forall |v: int| #[trigger] out.values()(v) <==> self.values()(v) && bound.admits_below(v, strict), !(self is Bounds) ==> out == self))]
    pub fn below(self, bound: Self, strict: bool) -> Self {
        let upper = match (self, bound) {
            (Self::Bounds(_), Self::Bounds(bound)) => bound.upper,
            (Self::Bounds(_), Self::Bottom) => return Self::Bottom,
            _ => return self,
        };
        let upper = if strict && !is_open_end(upper) {
            upper - 1
        } else {
            upper
        };
        self.intersect(Self::Bounds(Interval {
            lower: i128::MIN,
            upper,
        }))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self is Bounds ==> forall |v: int| #[trigger] out.values()(v) <==> self.values()(v) && bound.admits_above(v, strict), !(self is Bounds) ==> out == self))]
    pub fn above(self, bound: Self, strict: bool) -> Self {
        let lower = match (self, bound) {
            (Self::Bounds(_), Self::Bounds(bound)) => bound.lower,
            (Self::Bounds(_), Self::Bottom) => return Self::Bottom,
            _ => return self,
        };
        let lower = if strict && !is_open_end(lower) {
            lower + 1
        } else {
            lower
        };
        self.intersect(Self::Bounds(Interval {
            lower,
            upper: i128::MAX,
        }))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |v: int, double: int| self.values()(v) && #[trigger] rounds_to(v, double) ==> out.values()(double)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(final_ => ensures
        self.le(final_), next.le(final_), covers(final_.values(), self.values()), covers(final_.values(), next.values()),
        feedback is Impossible ==> least(self, next, final_),
        feedback is Possible ==> self.moves_to_an_end(final_, ends)))]
    pub fn widen(self, next: Self, feedback: Feedback, ends: Ends) -> Self {
        match (self, self.join(next)) {
            (Self::Bounds(old), Self::Bounds(joined)) if feedback == Feedback::Possible => {
                let limits = match ends {
                    Ends::Lengths => Interval {
                        lower: Self::step_down(joined.lower),
                        upper: Self::step_up(joined.upper),
                    },
                    Ends::Registers => joined.coverage().1,
                };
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures end <= out, Self::UPPER_ENDS@.contains(out)))]
    fn step_up(end: i128) -> i128 {
        let [first, second, third, last] = Self::UPPER_ENDS;
        if end <= first {
            first
        } else if end <= second {
            second
        } else if end <= third {
            third
        } else {
            last
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out <= end, Self::LOWER_ENDS@.contains(out)))]
    fn step_down(end: i128) -> i128 {
        let [first, second, third, last] = Self::LOWER_ENDS;
        if end >= first {
            first
        } else if end >= second {
            second
        } else if end >= third {
            third
        } else {
            last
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
