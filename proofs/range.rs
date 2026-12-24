use crate::law::{Cases, Order, between, corners_bound_box, covers, least, monotone_in_each_argument};
pub use brackets::*;
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive, brackets::image_covers_results, brackets::exact_results_include_corners, brackets::signed, brackets::results_cover_signed_words, brackets::corners_bound_operands, brackets::division_stays_within_the_dividend, brackets::negative_factors_of_zero, brackets::registers_compute, brackets::computing_registers_hold_results, brackets::bounded_results_have_ends, brackets::registers_keep_low_bits, brackets::computing_registers_hold_brackets };
impl Order for Range {
    open spec fn le(self, b: Self) -> bool {
        match (self, b) { (Self::Bottom, _) | (_, Self::Unknown) => true, (Self::Bounds(x), Self::Bounds(y)) => x.le(y), _ => false }
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
mod brackets {
    use super::*;
    pub open spec fn floor() -> int { i128::MIN as int }
    pub open spec fn ceiling() -> int { i128::MAX as int }
    pub open spec fn finite(v: int) -> bool { floor() < v < ceiling() }
    pub open spec fn modeled(v: int) -> bool { -ceiling() < v < ceiling() }
    pub open spec fn capped(v: int) -> int { if v < floor() { floor() } else if v > ceiling() { ceiling() } else { v } }
    pub open spec fn absorbing_sum(x: int, y: int) -> int {
        if x <= floor() || y <= floor() { floor() } else if x >= ceiling() || y >= ceiling() { ceiling() } else { capped(x + y) }
    }
    pub open spec fn opposite_end(v: int) -> int { if v <= floor() { ceiling() } else if v >= ceiling() { floor() } else { -v } }
    pub open spec fn absorbing_product(x: int, y: int) -> int {
        if x == 0 || y == 0 { 0 } else if finite(x) && finite(y) { capped(x * y) } else if (x < 0) == (y < 0) { ceiling() } else { floor() }
    }
    pub open spec fn signed_operands(x: int, y: int) -> bool { true }
    pub open spec fn as_signed_word(v: int) -> i32 { (v % 0x1_0000_0000) as u32 as i32 }
    pub open spec fn smaller(x: int, y: int) -> int { if x < y { x } else { y } }
    pub open spec fn larger(x: int, y: int) -> int { if x < y { y } else { x } }
    pub open spec fn toward_zero(x: int, f: spec_fn(int) -> int) -> int { if x < 0 { -f(-x) } else { f(x) } }
    pub open spec fn largest_remainder(y: int) -> int { if y >= ceiling() { ceiling() } else { y - 1 } }
    pub open spec fn largest_consecutive_double() -> int { 0x20_0000_0000_0000 }
    pub open spec fn consecutive_double(v: int) -> bool { -largest_consecutive_double() <= v <= largest_consecutive_double() }
    pub open spec fn rounds_to(v: int, double: int) -> bool {
        let end = largest_consecutive_double();
        if v < -end { double <= -end } else if v > end { end <= double } else { double == v }
    }
    impl Interval {
        pub open spec fn values(self) -> Cases<int> { |v: int| (self.lower == floor() || self.lower <= v) && (self.upper == ceiling() || v <= self.upper) }
        pub open spec fn bounded(self) -> bool { self.lower <= self.upper && modeled(self.lower as int) && modeled(self.upper as int) }
    }
    impl Range {
        pub open spec fn values(self) -> Cases<int> {
            match self { Self::Bottom => |v: int| false, Self::Bounds(i) => i.values(), Self::Unknown => |v: int| true }
        }
        pub open spec fn moves_to_an_end(self, next: Range, ends: Ends) -> bool {
            match (self, next) {
                (Range::Bounds(a), Range::Bounds(b)) => (a.lower == b.lower || ends.lower(b.lower)) && (a.upper == b.upper || ends.upper(b.upper)),
                _ => self is Bottom || next is Unknown,
            }
        }
        pub open spec fn nonempty(self) -> bool { self matches Self::Bounds(i) ==> i.bounded() }
        pub open spec fn admits_below(self, v: int, strict: bool) -> bool {
            match self { Self::Bottom => false, Self::Bounds(i) => i.upper == ceiling() || v < i.upper || v == i.upper && (!strict || i.upper == floor()), Self::Unknown => true }
        }
        pub open spec fn admits_above(self, v: int, strict: bool) -> bool {
            match self { Self::Bottom => false, Self::Bounds(i) => i.lower == floor() || i.lower < v || v == i.lower && (!strict || i.lower == ceiling()), Self::Unknown => true }
        }
    }
    impl Ends {
        pub open spec fn lower(self, end: i128) -> bool {
            match self {
                Self::Lengths => Range::LOWER_ENDS@.contains(end),
                Self::Registers => Integer::lower_end(end),
            }
        }
        pub open spec fn upper(self, end: i128) -> bool {
            match self {
                Self::Lengths => Range::UPPER_ENDS@.contains(end),
                Self::Registers => Integer::upper_end(end),
            }
        }
    }
    impl Operator {
        pub open spec fn applies(self, x: int, y: int) -> bool { modeled(x) && modeled(y) && self.within(x, y) }
        pub open spec fn is_bitwise(self) -> bool { self is And || self is Or || self is Xor }
        pub open spec fn divides(self) -> bool { self is Div || self is Rem }
        pub open spec fn is_arithmetic(self) -> bool { self is Add || self is Sub || self is Mul || self.divides() }
        pub open spec fn yields_integers(self, precision: Precision) -> bool { self.is_arithmetic() && (self is Div ==> precision is Exact) }
        pub open spec fn negative_zero(self, x: int, y: int) -> bool { self is Mul && x * y == 0 && (x < 0 || y < 0) || self is Rem && x < 0 }
        pub open spec fn brackets(self, a: Range, b: Range, i: Interval) -> bool {
            a matches Range::Bounds(p) && b matches Range::Bounds(q) && self.within_box(p, q) && least_around_results(self, p, q, i)
        }
        pub open spec fn signs_a_zero(self, a: Interval, b: Interval) -> bool {
            self is Mul && (a.lower < 0 && b.lower <= 0 <= b.upper || b.lower < 0 && a.lower <= 0 <= a.upper) || self is Rem && a.lower < 0
        }
        pub open spec fn returns_negative_zero(self, a: Range, b: Range) -> bool {
            exists |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) && #[trigger] self.negative_zero(x, y)
        }
        pub open spec fn stays_bounded(self, a: Interval, b: Interval) -> bool {
            self.is_arithmetic() && a.bounded() && b.bounded() && self.within_box(a, b) && exists |j: Interval| j.bounded() && #[trigger] covers(j.values(), self.results(a.values(), b.values()))
        }
        pub open spec fn avoids_rounding(self, x: int, y: int) -> bool {
            if self.divides() { consecutive_double(x) && consecutive_double(y) } else { consecutive_double(self.exact(x, y)) }
        }
        pub open spec fn returned_by(self, r: Integer, precision: Precision, observed: ObservedBits, x: int, y: int) -> bool {
            let (result, register) = (self.exact(x, y), r.wrapped(self.exact(r.wrapped(x), r.wrapped(y))));
            &&& self.within(x, y)
            &&& precision is Double ==> self.avoids_rounding(x, y) && !(observed is All && self.negative_zero(x, y))
            &&& register == if observed is All { result } else { r.wrapped(result) }
        }
        pub open spec fn computed_by(self, r: Integer, a: Range, b: Range, precision: Precision, observed: ObservedBits) -> bool {
            forall |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) ==> #[trigger] self.returned_by(r, precision, observed, x, y)
        }
        pub open spec fn exceeds_registers(self, a: Range, b: Range, domain: Integer, precision: Precision, observed: ObservedBits) -> bool {
            a.nonempty() && b.nonempty() ==> forall |r: Integer| domain.range().le(#[trigger] r.range()) && a.le(Range::Bounds(r.range())) && b.le(Range::Bounds(r.range())) ==> !self.computed_by(r, a, b, precision, observed)
        }
        pub open spec fn within_box(self, a: Interval, b: Interval) -> bool {
            forall |x: int, y: int| a.values()(x) && b.values()(y) ==> #[trigger] self.within(x, y)
        }
        pub open spec fn within_corners(self, a: Interval, b: Interval) -> bool {
            self.within(a.lower as int, b.lower as int) && self.within(a.upper as int, b.upper as int)
        }
        pub open spec fn within(self, x: int, y: int) -> bool {
            match self {
                Self::Add | Self::Sub | Self::Mul => true,
                Self::Div => finite(x) && 1 <= y,
                Self::Rem => 1 <= y,
                _ => 0 <= x < 0x8000_0000 && 0 <= y < 0x8000_0000 && (self is Shr ==> y < 32),
            }
        }
        pub open spec fn exact(self, x: int, y: int) -> int {
            let (a, b) = (x as u32, y as u32);
            match self {
                Self::Add => x + y, Self::Sub => x - y, Self::Mul => x * y,
                Self::Div => toward_zero(x, |v: int| v / y), Self::Rem => toward_zero(x, |v: int| v % y),
                Self::And => (a & b) as int, Self::Or => (a | b) as int, Self::Xor => (a ^ b) as int, Self::Shr => (a >> b) as int,
            }
        }
        pub open spec fn least(self) -> spec_fn(int, int) -> int {
            match self {
                Self::Add => |x: int, y: int| absorbing_sum(x, y), Self::Sub => |x: int, y: int| absorbing_sum(x, opposite_end(y)), Self::Mul => |x: int, y: int| absorbing_product(x, y),
                Self::Div => |x: int, y: int| if y >= ceiling() { 0 } else { toward_zero(x, |v: int| v / larger(y, 1)) },
                Self::Rem => |x: int, y: int| if x < 0 { larger(x, opposite_end(largest_remainder(y))) } else { 0 },
                Self::Or => |x: int, y: int| larger(x, y),
                _ => |x: int, y: int| 0,
            }
        }
        pub open spec fn greatest(self) -> spec_fn(int, int) -> int {
            match self {
                Self::Or | Self::Xor => |x: int, y: int| x + y,
                Self::And => |x: int, y: int| smaller(x, y),
                Self::Rem => |x: int, y: int| if x < 0 { 0 } else { smaller(x, largest_remainder(y)) },
                Self::Shr => |x: int, y: int| x,
                _ => self.least(),
            }
        }
        pub open spec fn signed_words(self, a: Cases<int>, b: Cases<int>) -> Cases<int> {
            |r: int| exists |x: int, y: int| #[trigger] signed_operands(x, y) && a(x) && b(y) && r == self.on_words(as_signed_word(x), as_signed_word(y))
        }
        pub open spec fn on_words(self, x: i32, y: i32) -> int {
            match self { Self::And => (x & y) as int, Self::Or => (x | y) as int, _ => (x ^ y) as int }
        }
        pub open spec fn results(self, a: Cases<int>, b: Cases<int>) -> Cases<int> {
            |r: int| exists |x: int, y: int| #[trigger] self.applies(x, y) && a(x) && b(y) && r == self.exact(x, y)
        }
    }
    impl Precision {
        pub open spec fn returns(self, exact: int, result: int) -> bool { match self { Self::Double => rounds_to(exact, result), Self::Exact => result == exact } }
        pub open spec fn returned(self, exact: Cases<int>) -> Cases<int> { |r: int| exists |v: int| exact(v) && #[trigger] self.returns(v, r) }
    }
    pub open spec fn around(op: Operator, i: Interval, x: i128, y: i128) -> bool { i.lower <= op.least()(x as int, y as int) && op.greatest()(x as int, y as int) <= i.upper }
    pub open spec fn cornered(op: Operator, a: Interval, b: Interval, i: Interval) -> bool {
        around(op, i, a.lower, b.lower) && around(op, i, a.lower, b.upper) && around(op, i, a.upper, b.lower) && around(op, i, a.upper, b.upper)
    }
    pub open spec fn least_around_results(op: Operator, a: Interval, b: Interval, i: Interval) -> bool {
        op.least() == op.greatest() && a.bounded() && b.bounded() ==>
            forall |j: Interval| #[trigger] covers(j.values(), op.results(a.values(), b.values())) ==> i.le(j)
    }
    pub broadcast proof fn image_covers_results(op: Operator, a: Interval, b: Interval, i: Interval)
        requires cornered(op, a, b, i),
        ensures #[trigger] covers(i.values(), op.results(a.values(), b.values())),
    {
        products_are_monotone_in_each_argument();
        quotients_are_monotone_in_each_argument();
        assert(monotone_in_each_argument(op.least()) && monotone_in_each_argument(op.greatest()));
        assert forall |x: int, y: int| #[trigger] op.applies(x, y) && a.values()(x) && b.values()(y) implies i.values()(op.exact(x, y)) by {
            corners_bound_box(op.least(), (a.lower as int, a.upper as int), (b.lower as int, b.upper as int), x, y);
            corners_bound_box(op.greatest(), (a.lower as int, a.upper as int), (b.lower as int, b.upper as int), x, y);
            brackets_hold(op, x, y);
        }
    }
    pub broadcast proof fn division_stays_within_the_dividend(op: Operator, a: Interval, b: Interval, i: Interval)
        requires op.divides(), a.bounded(), #[trigger] least_around_corners(op, a, b, i), op.within_corners(a, b),
        ensures i.le(Interval { lower: smaller(a.lower as int, 0) as i128, upper: larger(a.upper as int, 0) as i128 }),
    {
        let hull = Interval { lower: smaller(a.lower as int, 0) as i128, upper: larger(a.upper as int, 0) as i128 };
        assert forall |x: i128, y: i128| (x == a.lower || x == a.upper) && (y == b.lower || y == b.upper) implies #[trigger] around(op, hull, x, y) by {
            quotients_move_toward_zero(x as int, larger(y as int, 1));
        }
        assert(cornered(op, a, b, hull));
    }
    proof fn quotients_move_toward_zero(x: int, y: int)
        requires 1 <= y,
        ensures between(0, toward_zero(x, |v: int| v / y), x), between(0, toward_zero(x, |v: int| v % y), x), -y < toward_zero(x, |v: int| v % y) < y,
    {
        let v = if x < 0 { -x } else { x };
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(v, 1, y);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(v, y);
        vstd::arithmetic::div_mod::lemma_mod_bound(v, y);
        vstd::arithmetic::div_mod::lemma_mod_decreases(v as nat, y as nat);
    }
    proof fn quotients_are_monotone_in_each_argument() ensures monotone_in_each_argument(Operator::Div.least()) {
        let f = Operator::Div.least();
        assert forall |a: int, x: int, b: int, y: int| between(a, x, b) implies #[trigger] between(f(a, y), f(x, y), f(b, y)) by {
            quotients_are_ordered(a, x, y, y); quotients_are_ordered(x, b, y, y); quotients_are_ordered(b, x, y, y); quotients_are_ordered(x, a, y, y);
        }
        assert forall |x: int, a: int, y: int, b: int| between(a, y, b) implies #[trigger] between(f(x, a), f(x, y), f(x, b)) by {
            quotients_are_ordered(x, x, a, y); quotients_are_ordered(x, x, y, b); quotients_are_ordered(x, x, b, y); quotients_are_ordered(x, x, y, a);
        }
    }
    proof fn quotients_are_ordered(a: int, x: int, y: int, z: int)
        ensures ({
            let f = Operator::Div.least();
            &&& a <= x && y == z ==> f(a, y) <= f(x, y)
            &&& a == x && y <= z ==> between(0, f(a, z), f(a, y))
        }),
    {
        let (p, q) = (larger(y, 1), larger(z, 1));
        quotients_move_toward_zero(a, p); quotients_move_toward_zero(x, p); quotients_move_toward_zero(a, q);
        if a <= x && y == z {
            if a >= 0 { vstd::arithmetic::div_mod::lemma_div_is_ordered(a, x, p); }
            if x < 0 { vstd::arithmetic::div_mod::lemma_div_is_ordered(-x, -a, p); }
        }
        if a == x && y <= z { vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(if a < 0 { -a } else { a }, p, q); }
    }
    pub broadcast proof fn negative_factors_of_zero(op: Operator, a: Interval, b: Interval)
        ensures
            #[trigger] op.returns_negative_zero(Range::Bounds(a), Range::Bounds(b)) ==> op.signs_a_zero(a, b),
            a.bounded() && b.bounded() && op.signs_a_zero(a, b) ==> op.returns_negative_zero(Range::Bounds(a), Range::Bounds(b)),
    {
        assert(forall |x: int, y: int| #[trigger] op.negative_zero(x, y) ==> op is Rem && x < 0 || op is Mul && (x < 0 && y == 0 || y < 0 && x == 0)) by { signs(); }
        assert(op is Rem && a.lower < 0 ==> op.negative_zero(a.lower as int, b.lower as int));
        assert(op is Mul && a.lower < 0 ==> op.negative_zero(a.lower as int, 0)) by { signs(); }
        assert(op is Mul && b.lower < 0 ==> op.negative_zero(0, b.lower as int)) by { signs(); }
    }
    proof fn signs() ensures forall |x: int, y: int| #[trigger] (x * y) == 0 <==> x == 0 || y == 0 {
        assert forall |x: int, y: int| #[trigger] (x * y) == 0 <==> x == 0 || y == 0 by { signed(x, y); }
    }
    pub broadcast proof fn registers_compute(op: Operator, r: Integer, a: Range, b: Range, precision: Precision, observed: ObservedBits, i: Interval)
        requires
            op.is_arithmetic(), #[trigger] covers(i.values(), op.results(a.values(), b.values())),
            (a matches Range::Bounds(x) && b matches Range::Bounds(y) && op.within_box(x, y) && (op.divides() ==> x.le(r.range()) && y.le(r.range()) && (precision is Double ==> x.le(Interval::CONSECUTIVE_DOUBLES) && y.le(Interval::CONSECUTIVE_DOUBLES)))),
            !op.divides() ==> (precision is Double ==> i.le(Interval::CONSECUTIVE_DOUBLES)) && (observed is All ==> i.le(r.range())),
            precision is Double && observed is All ==> !op.returns_negative_zero(a, b),
        ensures #[trigger] op.computed_by(r, a, b, precision, observed),
    {
        assert forall |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) implies #[trigger] op.returned_by(r, precision, observed, x, y) by {
            assert(op.within(x, y));
            assert(op.applies(x, y));
            assert(op.results(a.values(), b.values())(op.exact(x, y)));
            wrapped_operands_give_wrapped_results(op, r, x, y);
            r.wrapping_keeps_values_in_range(op.exact(x, y));
            if op.divides() { quotients_move_toward_zero(x, y); }
        }
    }
    pub broadcast proof fn registers_keep_low_bits(op: Operator, r: Integer, a: Range, b: Range)
        requires op.is_arithmetic(), !op.divides(),
        ensures #[trigger] op.computed_by(r, a, b, Precision::Exact, ObservedBits::Low),
    {
        assert forall |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) implies #[trigger] op.returned_by(r, Precision::Exact, ObservedBits::Low, x, y) by {
            wrapped_operands_give_wrapped_results(op, r, x, y);
        }
    }
    proof fn wrapped_operands_give_wrapped_results(op: Operator, r: Integer, x: int, y: int)
        requires op.is_arithmetic(), op.divides() ==> r.range().lower <= x <= r.range().upper && r.range().lower <= y <= r.range().upper,
        ensures r.wrapped(op.exact(r.wrapped(x), r.wrapped(y))) == r.wrapped(op.exact(x, y)),
    {
        let (m, p, q) = (r.patterns(), r.wrapping_drops_whole_turns(x), r.wrapping_drops_whole_turns(y));
        r.wrapping_keeps_values_in_range(x);
        r.wrapping_keeps_values_in_range(y);
        let turns = match op { Operator::Add => -(p + q), Operator::Sub => q - p, Operator::Mul => m * (p * q) - p * y - x * q, _ => 0 };
        assert((x - m * p) + (y - m * q) == x + y + m * -(p + q)) by (nonlinear_arith);
        assert((x - m * p) - (y - m * q) == x - y + m * (q - p)) by (nonlinear_arith);
        assert((x - m * p) * (y - m * q) == x * y + m * (m * (p * q) - p * y - x * q)) by (nonlinear_arith);
        r.whole_turns_wrap_away(op.exact(x, y), turns);
    }
    pub broadcast proof fn computing_registers_hold_results(op: Operator, r: Integer, a: Range, b: Range, precision: Precision, observed: ObservedBits)
        requires op.is_arithmetic(), a is Bounds, b is Bounds, a.nonempty(), b.nonempty(), #[trigger] op.computed_by(r, a, b, precision, observed), op.divides() ==> (a matches Range::Bounds(p) && p.le(r.range())),
        ensures
            (a matches Range::Bounds(p) && b matches Range::Bounds(q) && op.within_box(p, q) && {
                &&& precision is Double || observed is All || op.divides() ==> op.stays_bounded(p, q)
                &&& observed is All ==> covers(r.range().values(), op.results(p.values(), q.values()))
                &&& precision is Double ==> covers(Interval::CONSECUTIVE_DOUBLES.values(), op.results(p.values(), q.values()))
                &&& precision is Double && op.divides() ==> p.le(Interval::CONSECUTIVE_DOUBLES) && q.le(Interval::CONSECUTIVE_DOUBLES)
            }),
            precision is Double && observed is All ==> !op.returns_negative_zero(a, b),
    {
        let (p, q) = match (a, b) { (Range::Bounds(p), Range::Bounds(q)) => (p, q), _ => arbitrary() };
        assert forall |x: int, y: int| p.values()(x) && q.values()(y) implies #[trigger] op.within(x, y) by {
            assert(op.returned_by(r, precision, observed, x, y));
        }
        assert forall |v: int| #[trigger] op.results(p.values(), q.values())(v) implies {
            &&& precision is Double ==> Interval::CONSECUTIVE_DOUBLES.values()(v)
            &&& observed is All || op.divides() ==> r.range().values()(v)
        } by {
            let (x, y) = choose |x: int, y: int| #[trigger] op.applies(x, y) && p.values()(x) && q.values()(y) && v == op.exact(x, y);
            assert(op.returned_by(r, precision, observed, x, y));
            if op.divides() { quotients_move_toward_zero(x, y); }
            r.wrapping_keeps_values_in_range(op.exact(r.wrapped(x), r.wrapped(y)));
        }
        let results = op.results(p.values(), q.values());
        assert(r.range().bounded() && Interval::CONSECUTIVE_DOUBLES.bounded());
        assert(observed is All || op.divides() ==> covers(r.range().values(), results));
        assert(precision is Double ==> covers(Interval::CONSECUTIVE_DOUBLES.values(), results));
        assert(op.returned_by(r, precision, observed, p.lower as int, q.lower as int) && op.returned_by(r, precision, observed, p.upper as int, q.upper as int));
        if precision is Double && observed is All && op.returns_negative_zero(a, b) {
            let (x, y) = choose |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) && #[trigger] op.negative_zero(x, y);
            assert(op.returned_by(r, precision, observed, x, y));
        }
    }
    pub broadcast proof fn bounded_results_have_ends(op: Operator, a: Interval, b: Interval, i: Interval)
        requires #[trigger] least_around_corners(op, a, b, i), op.stays_bounded(a, b),
        ensures i != Interval::FULL,
    {
        assert(op.within(a.lower as int, b.lower as int) && op.within(a.upper as int, b.upper as int));
        if op.divides() {
            division_stays_within_the_dividend(op, a, b, i);
        } else {
            assert(op.least() == op.greatest());
            exact_results_include_corners(op, a, b, choose |j: Interval| j.bounded() && #[trigger] covers(j.values(), op.results(a.values(), b.values())));
        }
    }
    pub broadcast proof fn computing_registers_hold_brackets(op: Operator, r: Integer, a: Range, b: Range, precision: Precision, observed: ObservedBits, i: Interval)
        requires op is Add || op is Sub || op is Mul, a.nonempty(), b.nonempty(), #[trigger] op.brackets(a, b, i), #[trigger] op.computed_by(r, a, b, precision, observed),
        ensures
            observed is All ==> i.le(r.range()),
            precision is Double ==> i.le(Interval::CONSECUTIVE_DOUBLES),
    {
        assert(op.least() == op.greatest());
        computing_registers_hold_results(op, r, a, b, precision, observed);
    }
    pub open spec fn low_bits(v: int) -> int { (as_signed_word(v) as u32 & 0x7fff_ffff) as int }
    proof fn signed_word_operands(op: Operator, x: int, y: int)
        requires op.is_bitwise(),
        ensures
            0 <= low_bits(x) < 0x8000_0000, 0 <= low_bits(y) < 0x8000_0000,
            0 <= x < 0x8000_0000 && 0 <= y < 0x8000_0000 ==> op.on_words(as_signed_word(x), as_signed_word(y)) == op.exact(x, y),
            op is And && 0 <= y < 0x8000_0000 ==> op.on_words(as_signed_word(x), as_signed_word(y)) == op.exact(low_bits(x), y),
            op is And && 0 <= x < 0x8000_0000 ==> op.on_words(as_signed_word(x), as_signed_word(y)) == op.exact(x, low_bits(y)),
    {
        let (p, q) = (as_signed_word(x), as_signed_word(y));
        let (a, b) = (p as u32, q as u32);
        assert((a & 0x7fff_ffff) < 0x8000_0000 && (b & 0x7fff_ffff) < 0x8000_0000) by (bit_vector);
        assert(p >= 0 && q >= 0 ==> (p & q) >= 0 && (p | q) >= 0 && (p ^ q) >= 0) by (bit_vector);
        assert((p & q) as u32 == a & b && (p | q) as u32 == a | b && (p ^ q) as u32 == a ^ b) by (bit_vector) requires a == p as u32, b == q as u32;
        assert(q >= 0 ==> (p & q) >= 0 && (a & b) == ((a & 0x7fff_ffff) & b)) by (bit_vector) requires b == q as u32;
        assert(p >= 0 ==> (p & q) >= 0 && (a & b) == (a & (b & 0x7fff_ffff))) by (bit_vector) requires a == p as u32;
    }
    pub open spec fn nonnegative_words() -> Range { Range::Bounds(Interval { lower: 0, upper: i32::MAX as i128 }) }
    pub broadcast proof fn results_cover_signed_words(op: Operator, a: Range, b: Range, left: Range, right: Range, fact: Cases<int>)
        requires
            op.is_bitwise(), #[trigger] covers(fact, op.results(left.values(), right.values())),
            (left matches Range::Bounds(l) && right matches Range::Bounds(r) && op.within_box(l, r)),
            a == left || op is And && left == nonnegative_words(),
            b == right || op is And && right == nonnegative_words(),
            a == left || b == right,
        ensures #[trigger] covers(fact, op.signed_words(a.values(), b.values())),
    {
        assert forall |v: int| #[trigger] op.signed_words(a.values(), b.values())(v) implies fact(v) by {
            let (x, y) = choose |x: int, y: int| #[trigger] signed_operands(x, y) && a.values()(x) && b.values()(y) && v == op.on_words(as_signed_word(x), as_signed_word(y));
            signed_word_operands(op, x, y);
            let p = if a == left { x } else { low_bits(x) };
            let q = if b == right { y } else { low_bits(y) };
            assert(op.within(p, q));
            assert(op.applies(p, q));
            assert(op.results(left.values(), right.values())(v));
        }
    }
    proof fn brackets_hold(op: Operator, x: int, y: int)
        requires op.applies(x, y),
        ensures op.least()(x, y) <= capped(op.exact(x, y)) <= op.greatest()(x, y),
    {
        match op {
            Operator::Add | Operator::Sub => {}
            Operator::Mul => signed(x, y),
            Operator::Div | Operator::Rem => quotients_move_toward_zero(x, y),
            _ => {
                let (a, b) = (x as u32, y as u32);
                assert(a < 0x8000_0000 && b < 0x8000_0000 ==> {
                    &&& a <= (a | b) && b <= (a | b) && (a | b) <= add(a, b) && (a ^ b) <= add(a, b)
                    &&& (a & b) <= a && (a & b) <= b && (b < 32 ==> (a >> b) <= a)
                }) by (bit_vector);
            }
        }
    }
    proof fn products_are_monotone_in_each_argument() ensures monotone_in_each_argument(|x: int, y: int| absorbing_product(x, y)) {
        assert forall |a: int, x: int, b: int, y: int| between(a, x, b) implies #[trigger] between(absorbing_product(a, y), absorbing_product(x, y), absorbing_product(b, y)) by {
            ordered(a, x, y); ordered(x, b, y); ordered(b, x, y); ordered(x, a, y);
        }
        assert forall |x: int, a: int, y: int, b: int| between(a, y, b) implies #[trigger] between(absorbing_product(x, a), absorbing_product(x, y), absorbing_product(x, b)) by {
            ordered(a, y, x); ordered(y, b, x); ordered(b, y, x); ordered(y, a, x);
            vstd::arithmetic::mul::lemma_mul_is_commutative(x, a);
            vstd::arithmetic::mul::lemma_mul_is_commutative(x, y);
            vstd::arithmetic::mul::lemma_mul_is_commutative(x, b);
        }
    }
    proof fn ordered(a: int, x: int, y: int)
        ensures a <= x ==> if y < 0 { absorbing_product(x, y) <= absorbing_product(a, y) } else { absorbing_product(a, y) <= absorbing_product(x, y) },
    {
        assert(a <= x ==> if y < 0 { x * y <= a * y } else { a * y <= x * y }) by (nonlinear_arith);
        signed(a, y);
        signed(x, y);
    }
    pub broadcast proof fn signed(x: int, y: int)
        ensures if x == 0 || y == 0 { #[trigger] (x * y) == 0 } else if (x < 0) == (y < 0) { x * y > 0 } else { x * y < 0 },
    {
        assert(if x == 0 || y == 0 { x * y == 0 } else if (x < 0) == (y < 0) { x * y > 0 } else { x * y < 0 }) by (nonlinear_arith);
    }
    pub broadcast proof fn corners_bound_operands(op: Operator, a: Interval, b: Interval)
        requires op.within_corners(a, b),
        ensures #[trigger] op.within_box(a, b),
    {}
    pub open spec fn least_around_corners(op: Operator, a: Interval, b: Interval, i: Interval) -> bool {
        cornered(op, a, b, i) && forall |j: Interval| #[trigger] cornered(op, a, b, j) ==> i.le(j)
    }
    pub broadcast proof fn exact_results_include_corners(op: Operator, a: Interval, b: Interval, j: Interval)
        requires
            op.least() == op.greatest(), a.bounded(), b.bounded(), op.within_box(a, b),
            #[trigger] covers(j.values(), op.results(a.values(), b.values())),
        ensures cornered(op, a, b, j),
    {
        corner_is_a_result(op, a, b, a.lower, b.lower, j);
        corner_is_a_result(op, a, b, a.lower, b.upper, j);
        corner_is_a_result(op, a, b, a.upper, b.lower, j);
        corner_is_a_result(op, a, b, a.upper, b.upper, j);
    }
    proof fn corner_is_a_result(op: Operator, a: Interval, b: Interval, x: i128, y: i128, j: Interval)
        requires
            op.least() == op.greatest(), a.bounded(), b.bounded(), op.within_box(a, b), a.values()(x as int), b.values()(y as int),
            x == a.lower || x == a.upper, y == b.lower || y == b.upper, covers(j.values(), op.results(a.values(), b.values())),
        ensures around(op, j, x, y),
    {
        assert(op.within(x as int, y as int));
        brackets_hold(op, x as int, y as int);
        assert(op.applies(x as int, y as int));
        assert(op.results(a.values(), b.values())(op.exact(x as int, y as int)));
    }
}
}
