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
pub enum Operand {
    Left,
    Right,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.returns_integers(precision)))]
    pub fn yields_integers(self, precision: Precision) -> bool {
        precision == Precision::Exact
            || matches!(self, Self::Add | Self::Sub | Self::Mul | Self::Rem)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires !self.is_bitwise(), ensures
        out matches Some(i) ==> self.within(x as int, y as int) && around(self, i, x, y) && forall |j: Interval| #[trigger] around(self, j, x, y) ==> i.le(j),
        out is None ==> !self.applies(x as int, y as int)))]
    fn corner(self, x: i128, y: i128) -> Option<Interval> {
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
            Self::Shl if !is_open_end(x) && y >= 0 => {
                let shifted = if x == 0 { 0 } else { product(x, power(y))? };
                (shifted, shifted)
            }
            Self::Shr if !is_open_end(x) && y >= 0 => {
                let shifted = x.checked_div_euclid(power(y))?;
                (shifted, shifted)
            }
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
        if matches!(self, Self::And | Self::Or | Self::Xor) {
            return Some(self.bits(a, b));
        }
        match self.hull(a, b) {
            Some(Interval::FULL) => None,
            hull => hull,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.is_bitwise(), ensures
        covers(out.values(), self.results(a.values(), b.values())),
        forall |r: Integer| a.le(r.range()) && b.le(r.range()) ==> out.le(#[trigger] r.range())
        decreases a.straddles() + b.straddles()))]
    fn bits(self, a: Interval, b: Interval) -> Interval {
        if let Some((negative, nonnegative)) = a.signs() {
            return self.bits(negative, b).join(self.bits(nonnegative, b));
        }
        if let Some((negative, nonnegative)) = b.signs() {
            return self.bits(a, negative).join(self.bits(a, nonnegative));
        }
        let (p, q) = (a.magnitudes(), b.magnitudes());
        let any = Interval::up_to(filled(p.upper.max(q.upper)));
        let both = Interval::up_to(p.upper.min(q.upper));
        let either = Interval {
            lower: p.lower.max(q.lower),
            ..any
        };
        match (self, a.lower < 0, b.lower < 0) {
            (Self::And, false, false) => both,
            (Self::And, false, true) => Interval::up_to(p.upper),
            (Self::And, true, false) => Interval::up_to(q.upper),
            (Self::And, true, true) => either.complement(),
            (Self::Or, false, false) => either,
            (Self::Or, false, true) => Interval::up_to(q.upper).complement(),
            (Self::Or, true, false) => Interval::up_to(p.upper).complement(),
            (Self::Or, true, true) => both.complement(),
            (_, a, b) if a == b => any,
            _ => any.complement(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.returns_integers(precision), ensures
        out matches Some(r) ==> self.computed_by(r, lhs, rhs, precision, observed) && (domain.range().le(r.range()) || self.exceeds_registers(lhs, rhs, domain.range(), precision, observed)),
        out is None ==> self.exceeds_registers(lhs, rhs, nothing(), precision, observed)))]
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
        let keeps_low_bits =
            observed == ObservedBits::Low && !matches!(self, Self::Div | Self::Rem | Self::Shr);
        if keeps_low_bits && precision == Precision::Exact {
            return Some(domain);
        }
        let held = match (self, lhs, rhs, results) {
            (_, _, _, Range::Bottom | Range::Unknown) => return None,
            (Self::Add | Self::Sub | Self::Mul | Self::Shl, _, _, Range::Bounds(results)) => {
                results
            }
            (Self::And, Range::Bounds(a), Range::Bounds(b), _)
                if b.lower >= 0 && (a.lower < 0 || b.upper <= a.upper) =>
            {
                b
            }
            (Self::And, Range::Bounds(a), _, _) if a.lower >= 0 => a,
            (_, Range::Bounds(a), Range::Bounds(b), _) => a.join(b),
            _ => return None,
        };
        if precision == Precision::Double
            && (!held.is_subset_of(Interval::CONSECUTIVE_DOUBLES)
                || observed == ObservedBits::All && self.may_return_negative_zero(lhs, rhs))
        {
            return None;
        }
        if keeps_low_bits {
            return Some(domain);
        }
        held.register(domain)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.rises_at_most(lhs, rhs, out)))]
    pub fn rise(self, lhs: Range, rhs: Range) -> Option<i128> {
        match (self, lhs, rhs) {
            (_, Range::Bottom, _) | (_, _, Range::Bottom) => Some(0),
            (Self::Add, _, Range::Bounds(added)) if !is_open_end(added.upper) => Some(added.upper),
            (Self::Sub, _, Range::Bounds(taken)) if !is_open_end(taken.lower) => Some(-taken.lower),
            (_, Range::Bounds(held), _)
                if held.lower >= 0
                    && matches!(self, Self::Div | Self::Rem | Self::Shr | Self::And) =>
            {
                Some(0)
            }
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        self.reads_only(operand, other.values(), observed, out),
        out is None ==> observed is None || !self.reads_only(operand, Range::Unknown.values(), observed, observed),
        (match (out, observed) { (Some(read), Some(bits)) => read.width() <= bits.width(), _ => true }),
        forall |mask: Integer| self is And && #[trigger] other.masks(mask) ==> (out matches Some(read) && read.width() <= mask.width())))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires y >= 0, ensures out == brackets::power(y as int), out >= 1))]
fn power(y: i128) -> i128 {
    if y >= 127 {
        i128::MAX
    } else {
        (1u128 << y) as i128
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires by < 128, returns brackets::spread(bits, by)))]
fn spread(bits: u128, by: u32) -> u128 {
    bits | bits >> by
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures v <= out, brackets::filled(out), forall |m: i128| v <= m && #[trigger] brackets::filled(m) ==> out <= m))]
fn filled(v: i128) -> i128 {
    let bits = if v < 0 { 0 } else { v as u128 };
    let bytes = spread(spread(spread(bits, 1), 2), 4);
    let words = spread(spread(bytes, 8), 16);
    spread(spread(words, 32), 64) as i128
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns opposite_end(end as int) as i128))]
fn negate(end: i128) -> i128 {
    match end {
        i128::MIN => i128::MAX,
        i128::MAX => i128::MIN,
        end => -end,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(v) ==> v == absorbing_product(x as int, y as int), out is None ==> (x == 0 || y == 0) && !(finite(x as int) && finite(y as int))))]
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
            Some(width) => self.held_by(width.limits()),
            None => self,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns brackets::held_by(self, limits)))]
    fn held_by(self, limits: Interval) -> Self {
        let limits = Self::Bounds(limits);
        if self.is_subset_of(limits) {
            self
        } else {
            limits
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

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.known_integers(precision)))]
    fn integers(self, precision: Precision) -> Self {
        match (self, precision) {
            (Self::Unknown, Precision::Exact) => Self::Bounds(Interval::FULL),
            _ => self,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures covers(out.values(), precision.returned(operator.results(self.values(), rhs.values())))))]
    pub fn combine(self, operator: Operator, rhs: Self, precision: Precision) -> Self {
        let exact = self
            .integers(precision)
            .exact(operator, rhs.integers(precision));
        match precision {
            Precision::Double => exact.rounded_to_double(),
            Precision::Exact => exact,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires word.width() == 32, operator.shifts() || operator.is_bitwise() || operator is Mul, ensures covers(out.values(), operator.word_results(word, self.values(), rhs.values()))))]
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
