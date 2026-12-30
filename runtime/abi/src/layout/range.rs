use super::numeric::{Integer, Interval};
use crate::join::Monotone;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Feedback {
    Impossible,
    Possible,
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

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns is_open_end(end)))]
fn is_open_end(end: i128) -> bool {
    end == i128::MIN || end == i128::MAX
}

impl Operator {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns precision is Exact || !(self is Div || self.shifts() || self.is_bitwise())))]
    pub fn yields_integers(self, precision: Precision) -> bool {
        precision == Precision::Exact
            || matches!(self, Self::Add | Self::Sub | Self::Mul | Self::Rem)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires !self.is_bitwise(), x != -i128::MAX, y != -i128::MAX, ensures self.meets(2 * ceiling(), x, y, out), match out {
        Some(i) => self is Rem && !modeled(y as int) || i.upper - i.lower == if self is Rem { abs(Self::furthest(x as int, y as int)) } else { 0 },
        None => !(modeled(x as int) && modeled(y as int) && self.accepts_second(y as int)) }))]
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
            Self::Rem if !is_open_end(x) && y >= 1 => {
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires !self.is_bitwise(), a.opens(), b.opens(), ensures out matches Some(i) ==> self.gives_corners(a, b, i), forall |d: Interval| #[trigger] self.stays(Range::Bounds(a), Range::Bounds(b), d) ==> (out matches Some(i) && i.le(d))))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(i) ==> self.maps(a.values(), b.values(), i.values()) && self.accepts(a.values(), b.values()), self.is_bitwise() ==> out is Some, forall |d: Interval| !self.is_bitwise() && #[trigger] self.stays(Range::Bounds(a), Range::Bounds(b), d) ==> (out matches Some(i) && i.le(d))))]
    pub fn image(self, a: Interval, b: Interval) -> Option<Interval> {
        if matches!(self, Self::And | Self::Or | Self::Xor) {
            return Some(self.bits(a, b));
        }
        match self.hull(a.opened(), b.opened()) {
            Some(Interval::FULL) => None,
            hull => hull,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.is_bitwise(), ensures self.maps(a.values(), b.values(), out.values()) decreases a.signs().is_some() as int + b.signs().is_some() as int))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.yields_integers(precision), ensures
        self is And && precision is Exact && (lhs.masks(domain) && !(rhs is Bottom) || rhs.masks(domain) && !(lhs is Bottom)) ==> out == Some(domain),
        forall |d: Interval| #[trigger] self.stays(lhs, rhs, d) && d.le(domain.limits()) && lhs.le(Range::Bounds(d)) && rhs.le(Range::Bounds(d)) && (self.shifts() ==> !rhs.reaches_up(domain.bits() as int))
            && (precision is Double ==> d.le(doubles()) && !(observed is All && self.makes_negative_zero(lhs, rhs))) ==> out == Some(domain),
        out matches Some(r) ==> forall |x: int, y: int| modeled(x) && modeled(y) && lhs.values()(x) && rhs.values()(y) ==> #[trigger] self.returned_by(r, precision, observed, x, y)))]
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
        if precision == Precision::Exact {
            return held.register(domain);
        }
        if !held.is_subset_of(Interval::CONSECUTIVE_DOUBLES)
            || observed == ObservedBits::All && self.may_return_negative_zero(lhs, rhs)
        {
            return None;
        }
        match (keeps_low_bits, lhs, rhs) {
            (true, _, _) if domain.bits() < 64 => Some(domain),
            (true, Range::Bounds(a), Range::Bounds(b)) => a.join(b).register(domain),
            (false, Range::Bounds(a), Range::Bounds(b)) => a.join(b).join(held).register(domain),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out matches Some(most) ==> forall |x: int, y: int| lhs.values()(x) && rhs.values()(y) && (self.is_bitwise() ==> modeled(x) && modeled(y)) ==> self.accepts_second(y) && #[trigger] self.exact(x, y) - x <= most))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        forall |x: int, u: int, y: int| other.values()(y) ==> #[trigger] self.reads_alike(operand, observed, out, x, u, y),
        forall |r: Integer| self is And && !(other is Bottom) && other.le(Range::Bounds(Interval { lower: 0, upper: #[trigger] r.limits().upper })) || observed == Some(r) && self.keeps_low_bits(operand) ==> (out matches Some(read) && read.bits() <= r.bits())))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out || forall |x: int, y: int| modeled(x) && modeled(y) && lhs.values()(x) && rhs.values()(y) ==> !#[trigger] self.negative_zero(x, y),
        out ==> self.makes_negative_zero(lhs, rhs)))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires x != -i128::MAX, y != -i128::MAX, ensures Operator::Add.meets(2 * ceiling(), x, y, single(out)), out is None ==> !modeled(x as int) && !modeled(y as int)))]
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

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires y >= 0, ensures out >= 1, forall |v: int| far(ceiling(), y, v) ==> far(ceiling(), out, #[trigger] pow2(v as nat) as int)))]
fn power(y: i128) -> i128 {
    if y >= 127 {
        i128::MAX
    } else {
        (1u128 << y) as i128
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures v <= out && all_ones(out)))]
pub(super) fn filled(v: i128) -> i128 {
    i128::MAX >> ((v.max(0) as u128).leading_zeros() - 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(returns (if end == i128::MIN { i128::MAX } else if end == i128::MAX { i128::MIN } else { (-end) as i128 })))]
fn negate(end: i128) -> i128 {
    match end {
        i128::MIN => i128::MAX,
        i128::MAX => i128::MIN,
        end => -end,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires x != -i128::MAX, y != -i128::MAX, ensures Operator::Mul.meets(ceiling(), x, y, single(out)), out is None ==> (x == 0 || y == 0) && !(modeled(x as int) && modeled(y as int))))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.opens(), covers(out.values(), self.values()), self.is_finite() ==> out == self))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(returns Self::Bounds(Interval { lower: value, upper: value })))]
    pub fn point(value: i128) -> Self {
        Self::Bounds(Interval::point(value))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns match self { Self::Bounds(i) => Some(i), _ => None }))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.le(Self::Bounds(domain.limits()))))]
    pub fn fits(self, domain: Integer) -> bool {
        self.is_subset_of(Self::Bounds(domain.limits()))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.le(Self::Bounds(doubles()))))]
    pub fn fits_exact_number(self) -> bool {
        self.is_subset_of(Self::Bounds(Interval::CONSECUTIVE_DOUBLES))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns match domain { Some(r) => Self::Bounds(r.limits()), None => Self::Unknown }))]
    pub fn of(domain: Option<Integer>) -> Self {
        Self::Unknown.clamp(domain)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns match domain { Some(r) => self.within(r.limits()), None => self }))]
    pub fn clamp(self, domain: Option<Integer>) -> Self {
        match domain {
            Some(width) => self.held_by(width.limits()),
            None => self,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.le(out), Self::Bounds(register.limits()).le(out)))]
    pub fn or_truncated(self, register: Integer) -> Self {
        self.join(Self::Bounds(register.limits()))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.within(limits)))]
    fn held_by(self, limits: Interval) -> Self {
        let limits = Self::Bounds(limits);
        if self.is_subset_of(limits) {
            self
        } else {
            limits
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures operator.maps(self.values(), rhs.values(), out.values()), out is Unknown || operator.accepts(self.values(), rhs.values()), operator.is_bitwise() && !(self is Unknown) && !(rhs is Unknown) ==> !(out is Unknown), forall |d: Interval| !operator.is_bitwise() && #[trigger] operator.stays(self, rhs, d) ==> (out matches Self::Bounds(i) && i.le(d))))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(returns (if self is Unknown && precision is Exact { Self::Bounds(Interval::FULL) } else { self })))]
    fn integers(self, precision: Precision) -> Self {
        match (self, precision) {
            (Self::Unknown, Precision::Exact) => Self::Bounds(Interval::FULL),
            _ => self,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |x: int, y: int, r: int| self.values()(x) && rhs.values()(y) && operator.applies(x, y) && #[trigger] precision.returns(operator.exact(x, y), r) ==> out.values()(r)))]
    pub fn combine(self, operator: Operator, rhs: Self, precision: Precision) -> Self {
        let exact = self
            .integers(precision)
            .exact(operator, rhs.integers(precision));
        match precision {
            Precision::Double => exact.rounded_to_double(),
            Precision::Exact => exact,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out is Unknown ==> self is Unknown || other is Unknown, forall |x: int, y: int| #[trigger] self.values()(x) && #[trigger] other.values()(y) ==> out.values()(if greatest { max(x, y) } else { min(x, y) })))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures match out { Some(r) => self.le(Self::Bounds(r.limits())), None => forall |r: Integer| !self.le(Self::Bounds(#[trigger] r.limits())) }))]
    pub fn register(self, domain: Integer) -> Option<Integer> {
        match self {
            Self::Bottom => Some(domain),
            Self::Bounds(held) => held.register(domain),
            Self::Unknown => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires word.bits() == 32, ensures forall |x: int, y: int| self.values()(x) && rhs.values()(y) ==> out.values()(#[trigger] operator.on_words(word, x, y))))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |v: int| v != floor() ==> #[trigger] out.values()(v) == (self.values()(v) && (self is Unknown || bound.reaches_up(v + strict as int)))))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |v: int| v != ceiling() ==> #[trigger] out.values()(v) == (self.values()(v) && (self is Unknown || bound.reaches_down(v - strict as int)))))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.le(out), next.le(out), feedback is Impossible ==> least(self, next, out), self matches Self::Bounds(a) ==> (out matches Self::Bounds(i) ==> feedback is Impossible || (i.lower == a.lower || is_end(i.lower)) && (i.upper == a.upper || is_end(i.upper)))))]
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
