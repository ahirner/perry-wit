use crate::law::{Cases, Order, between, corners_bound_box, covers, least, monotone_in_each_argument};
pub use brackets::*;
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive, brackets::filling_stays_below_the_double, brackets::image_covers_results, brackets::exact_results_include_corners, brackets::signed, brackets::doubles_reach_their_ends, brackets::corners_bound_operands, brackets::smaller_operands_give_fewer_results, brackets::counts_exceed_registers, brackets::quotients_by_powers_stay_bounded, brackets::powers_are_bounded, brackets::signs_split_results, brackets::magnitudes_bound_bits, brackets::register_ends_are_filled, brackets::spread_bits_fill, brackets::words_hold_results, brackets::low_bits_suffice, brackets::masks_hide_high_bits, brackets::high_bits_reach_low_bits, vstd::bits::lemma_u128_shl_is_mul, brackets::knowing_integers_keeps_values, brackets::division_stays_within_the_dividend, brackets::negative_factors_of_zero, brackets::registers_compute, brackets::computing_registers_hold_results, brackets::bounded_results_have_ends, brackets::registers_keep_low_bits, brackets::computing_registers_hold_brackets, brackets::ends_give_the_greatest_rise, brackets::parts_do_not_rise };
impl Order for Range {
    open spec fn le(self, b: Self) -> bool {
        match (self, b) { (Self::Bottom, _) | (_, Self::Unknown) => true, (Self::Bounds(x), Self::Bounds(y)) => x.le(y), _ => false }
    }
    proof fn ordered(self, b: Self, c: Self) {}
}
pub mod brackets {
    use super::*;
    use vstd::{arithmetic::{div_mod::*, mul::*, power2::*}, bits::*, math::{abs, max, min}};
    pub open spec fn floor() -> int { i128::MIN as int }
    pub open spec fn ceiling() -> int { i128::MAX as int }
    pub open spec fn finite(v: int) -> bool { floor() < v < ceiling() }
    pub open spec fn modeled(v: int) -> bool { -ceiling() < v < ceiling() }
    pub open spec fn capped(v: int) -> int { if v < floor() { floor() } else if v > ceiling() { ceiling() } else { v } }
    pub open spec fn is_end(v: i128) -> bool { v == floor() || modeled(v as int) || v == ceiling() }
    pub open spec fn nearest_modeled(v: int) -> int { if v <= -ceiling() { 1 - ceiling() } else if v >= ceiling() { ceiling() - 1 } else { v } }
    pub open spec fn absorbing_sum(x: int, y: int) -> int {
        if x <= floor() || y <= floor() { floor() } else if x >= ceiling() || y >= ceiling() { ceiling() } else { capped(x + y) }
    }
    pub open spec fn opposite_end(v: int) -> int { if v <= floor() { ceiling() } else if v >= ceiling() { floor() } else { -v } }
    pub open spec fn absorbing_product(x: int, y: int) -> int {
        if x == 0 || y == 0 { 0 } else if finite(x) && finite(y) { capped(x * y) } else if (x < 0) == (y < 0) { ceiling() } else { floor() }
    }
    pub open spec fn signed_operands(x: int, y: int) -> bool { true }
    pub open spec fn agree(bits: Option<Integer>, x: int, y: int) -> bool { match bits { Some(r) => r.wrapped(x) == r.wrapped(y), None => x == y } }
    pub open spec fn power(y: int) -> int { if y >= 127 { ceiling() } else { pow2(max(y, 0) as nat) as int } }
    pub open spec fn filled(m: i128) -> bool { m >= 0 && m as u128 & add(m as u128, 1) == 0 }
    pub open spec fn nearest_filled(v: i128, m: i128) -> bool { v <= m && filled(m) && forall |k: i128| v <= k && #[trigger] filled(k) ==> m <= k }
    pub broadcast proof fn filling_stays_below_the_double(v: i128, m: i128)
        requires #[trigger] nearest_filled(v, m), v >= 1,
        ensures m < 2 * v,
    {
        let w = m as u128;
        assert(w & add(w, 1) == 0 && w <= 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff ==> (w / 2) & add(w / 2, 1) == 0) by (bit_vector);
        assert(filled((m / 2) as i128));
    }
    pub open spec fn largest_remainder(y: int) -> int { if y >= ceiling() { ceiling() } else { y - 1 } }
    pub open spec fn largest_consecutive_double() -> int { 0x20_0000_0000_0000 }
    pub open spec fn consecutive_double(v: int) -> bool { -largest_consecutive_double() <= v <= largest_consecutive_double() }
    pub open spec fn rounds_to(v: int, double: int) -> bool {
        let end = largest_consecutive_double();
        if v < -end { double <= -end } else if v > end { end <= double } else { double == v }
    }
    impl Interval {
        pub open spec fn room(self) -> nat {
            let (below, above) = (|end: int| if end < self.lower { 1nat } else { 0 }, |end: int| if self.upper < end { 1nat } else { 0 });
            below(0) + below(-0x80) + below(-0x8000) + below(-0x8000_0000) + below(-0x8000_0000_0000_0000) + below(floor())
                + above(0x7f) + above(0xff) + above(0x7fff) + above(0xffff) + above(0x7fff_ffff) + above(0xffff_ffff) + above(0x7fff_ffff_ffff_ffff) + above(0xffff_ffff_ffff_ffff) + above(ceiling())
        }
        pub open spec fn values(self) -> Cases<int> { |v: int| (self.lower == floor() || self.lower <= v) && (self.upper == ceiling() || v <= self.upper) }
        pub open spec fn opens(self) -> bool { is_end(self.lower) && is_end(self.upper) && self.lower < ceiling() && floor() < self.upper }
        pub open spec fn bounded(self) -> bool { self.lower <= self.upper && modeled(self.lower as int) && modeled(self.upper as int) }
    }
    impl Range {
        pub open spec fn values(self) -> Cases<int> {
            match self { Self::Bottom => |v: int| false, Self::Bounds(i) => i.values(), Self::Unknown => |v: int| true }
        }
        pub open spec fn moves_to_an_end(self, next: Range, out: Range) -> bool {
            match (self, next, out) {
                (Range::Bounds(a), Range::Bounds(b), Range::Bounds(i)) => {
                    &&& out != self ==> i.room() < a.room()
                    &&& exists |j: Interval, e: Interval| #[trigger] least(self, next, Range::Bounds(j)) && #[trigger] j.enveloped(e)
                        && i.lower == (if j.lower < a.lower { e.lower } else { a.lower }) && i.upper == (if a.upper < j.upper { e.upper } else { a.upper })
                },
                _ => least(self, next, out),
            }
        }
        pub open spec fn doubles(self) -> Cases<int> { |double: int| exists |v: int| self.values()(v) && #[trigger] rounds_to(v, double) }
        pub open spec fn rounded_to(self, out: Range) -> bool {
            self matches Self::Bounds(i) && i.lower <= i.upper ==> covers(out.values(), self.doubles()) && forall |j: Range| #[trigger] covers(j.values(), self.doubles()) ==> out.le(j)
        }
        pub open spec fn known_integers(self, precision: Precision) -> Self {
            if self is Unknown && precision is Exact { Self::Bounds(Interval::FULL) } else { self }
        }
        pub open spec fn held_in(self, limits: Interval) -> bool { self is Bottom || (self matches Self::Bounds(i) && i.le(limits)) }
        pub open spec fn picks(self, other: Self, greatest: bool, out: Self) -> bool {
            let pick = |x: int, y: int| if greatest { max(x, y) } else { min(x, y) };
            &&& covers(out.values(), |v: int| exists |x: int, y: int| self.values()(x) && other.values()(y) && v == #[trigger] pick(x, y))
            &&& out is Bottom ==> self is Bottom || other is Bottom
            &&& out matches Range::Bounds(i) ==> self matches Range::Bounds(a) && other matches Range::Bounds(b) && i.lower == pick(a.lower as int, b.lower as int) && i.upper == pick(a.upper as int, b.upper as int)
            &&& out is Unknown ==> self is Unknown || other is Unknown
        }
        pub open spec fn masks(self, r: Integer) -> bool { self matches Self::Bounds(i) && 0 <= i.lower && i.le(r.range()) }
        pub open spec fn nonempty(self) -> bool { self matches Self::Bounds(i) ==> i.bounded() }
        pub open spec fn admits_below(self, v: int, strict: bool) -> bool {
            match self { Self::Bottom => false, Self::Bounds(i) => i.upper == ceiling() || v < i.upper || v == i.upper && (!strict || i.upper == floor()), Self::Unknown => true }
        }
        pub open spec fn admits_above(self, v: int, strict: bool) -> bool {
            match self { Self::Bottom => false, Self::Bounds(i) => i.lower == floor() || i.lower < v || v == i.lower && (!strict || i.lower == ceiling()), Self::Unknown => true }
        }
    }
    pub broadcast proof fn knowing_integers_keeps_values(a: Range, precision: Precision) ensures #[trigger] a.known_integers(precision).values() == a.values() {
        assert(a.known_integers(precision).values() =~= a.values());
    }
    pub broadcast proof fn doubles_reach_their_ends(a: Range, j: Range)
        requires a matches Range::Bounds(i) && i.lower <= i.upper, #[trigger] covers(j.values(), a.doubles()),
        ensures
            a matches Range::Bounds(i) && (j matches Range::Bounds(k) ==> {
                &&& if i.lower < -largest_consecutive_double() { k.lower == floor() } else { k.lower <= min(i.lower as int, largest_consecutive_double()) }
                &&& if i.upper > largest_consecutive_double() { k.upper == ceiling() } else { max(i.upper as int, -largest_consecutive_double()) <= k.upper }
            }),
            !(j is Bottom),
    {
        let end = largest_consecutive_double();
        let i = match a { Range::Bounds(i) => i, _ => arbitrary() };
        let k = match j { Range::Bounds(k) => k, _ => i };
        let low = if i.lower < -end { min(i.lower as int, k.lower - 1) } else { min(i.lower as int, end) };
        let high = if i.upper > end { max(i.upper as int, k.upper + 1) } else { max(i.upper as int, -end) };
        assert(rounds_to(i.lower as int, low) && rounds_to(i.upper as int, high));
        assert(a.doubles()(low) && a.doubles()(high));
    }
    pub open spec fn nothing() -> Interval { Interval { lower: i128::MAX, upper: i128::MIN } }
    impl Operator {
        pub open spec fn applies(self, x: int, y: int) -> bool { (self.is_bitwise() ==> modeled(x) && modeled(y)) && self.within(x, y) }
        pub open spec fn is_bitwise(self) -> bool { self is And || self is Or || self is Xor }
        pub open spec fn divides(self) -> bool { self is Div || self is Rem }
        pub open spec fn shifts(self) -> bool { self is Shl || self is Shr }
        pub open spec fn depends_on_high_bits(self) -> bool { self.divides() || self is Shr }
        pub open spec fn stays_between_operands(self) -> bool { self.depends_on_high_bits() || self.is_bitwise() }
        pub open spec fn holds_operands(self, r: Integer, a: Range, b: Range) -> bool {
            a.held_in(r.range()) && b.held_in(r.range()) || self is And && (a.masks(r) || b.masks(r))
        }
        pub open spec fn returns_integers(self, precision: Precision) -> bool { precision is Exact || self is Add || self is Sub || self is Mul || self is Rem }
        pub open spec fn summarized_by(self, a: Range, b: Range, out: Range) -> bool {
            &&& covers(out.values(), self.results(a.values(), b.values()))
            &&& out is Bottom ==> a is Bottom || b is Bottom
            &&& out matches Range::Bounds(i) ==> self.brackets(a, b, i)
            &&& out is Unknown ==> !(a is Bottom || b is Bottom) && !(a matches Range::Bounds(p) && b matches Range::Bounds(q) && (self.is_bitwise() || self.stays_bounded(p, q)))
        }
        pub open spec fn summarized_on(self, word: Integer, a: Range, b: Range, out: Range) -> bool {
            self.summarized_by(held_by(a, word.range()), held_by(b, if self.shifts() { Interval { lower: 0, upper: 31 } } else { word.range() }), out)
        }
        pub open spec fn bounds_bits(self, a: Interval, b: Interval, out: Interval) -> bool {
            let within = |lower: int, upper: int| out.le(Interval { lower: lower as i128, upper: upper as i128 });
            a.lower <= a.upper && b.lower <= b.upper ==> match self {
                Self::And => {
                    &&& 0 <= a.lower ==> within(0, a.upper as int)
                    &&& 0 <= b.lower ==> within(0, b.upper as int)
                    &&& a.upper < 0 && b.upper < 0 ==> within(floor(), min(a.upper as int, b.upper as int))
                },
                Self::Or => {
                    &&& a.upper < 0 ==> within(a.lower as int, -1)
                    &&& b.upper < 0 ==> within(b.lower as int, -1)
                    &&& 0 <= a.lower && 0 <= b.lower ==> within(max(a.lower as int, b.lower as int), ceiling())
                },
                _ => {
                    &&& a.upper < 0 && b.upper < 0 || 0 <= a.lower && 0 <= b.lower ==> within(0, ceiling())
                    &&& a.upper < 0 <= b.lower || b.upper < 0 <= a.lower ==> within(floor(), -1)
                },
            }
        }
        pub open spec fn negative_zero(self, x: int, y: int) -> bool { self is Mul && x * y == 0 && (x < 0 || y < 0) || self is Rem && x < 0 }
        pub open spec fn brackets(self, a: Range, b: Range, i: Interval) -> bool {
            a matches Range::Bounds(p) && b matches Range::Bounds(q) && self.within_box(p, q) && least_around_results(self, p, q, i)
        }
        pub open spec fn signs_a_zero(self, a: Range, b: Range) -> bool {
            &&& a.known_integers(Precision::Exact) matches Range::Bounds(a) && b.known_integers(Precision::Exact) matches Range::Bounds(b)
                && (self is Mul && (a.lower < 0 && b.lower <= 0 <= b.upper || b.lower < 0 && a.lower <= 0 <= a.upper) || self is Rem && a.lower < 0)
        }
        pub open spec fn returns_negative_zero(self, a: Range, b: Range) -> bool {
            exists |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) && #[trigger] self.negative_zero(x, y)
        }
        pub open spec fn stays_bounded(self, a: Interval, b: Interval) -> bool {
            a.bounded() && b.bounded() && self.within_box(a, b) && exists |j: Interval| j.bounded() && #[trigger] covers(j.values(), self.results(a.values(), b.values()))
        }
        pub open spec fn avoids_rounding(self, x: int, y: int) -> bool {
            if self.divides() { consecutive_double(x) && consecutive_double(y) } else { consecutive_double(self.exact(x, y)) }
        }
        pub open spec fn returned_by(self, r: Integer, precision: Precision, observed: ObservedBits, x: int, y: int) -> bool {
            let (result, register) = (self.exact(x, y), r.wrapped(self.exact(precision.converted(r, x), precision.converted(r, y))));
            &&& self.within(x, y) && (self.shifts() ==> y < r.width())
            &&& precision is Double ==> self.avoids_rounding(x, y) && !(observed is All && self.negative_zero(x, y))
            &&& register == if observed is All { result } else { r.wrapped(result) }
        }
        pub open spec fn computed_by(self, r: Integer, a: Range, b: Range, precision: Precision, observed: ObservedBits) -> bool {
            forall |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) ==> #[trigger] self.returned_by(r, precision, observed, x, y)
        }
        pub open spec fn exceeds_registers(self, a: Range, b: Range, domain: Interval, precision: Precision, observed: ObservedBits) -> bool {
            a.nonempty() && b.nonempty() ==> forall |r: Integer| domain.le(#[trigger] r.range()) && self.holds_operands(r, a, b) ==> !self.computed_by(r, a, b, precision, observed)
        }
        pub open spec fn placed(self, operand: Operand, x: int, y: int) -> int { if operand is Left { self.exact(x, y) } else { self.exact(y, x) } }
        pub open spec fn accepts(self, operand: Operand, x: int, y: int) -> bool { if operand is Left { self.applies(x, y) } else { self.applies(y, x) } }
        pub open spec fn reads_alike(self, operand: Operand, observed: Option<Integer>, read: Option<Integer>, x: int, u: int, y: int) -> bool {
            self.accepts(operand, x, y) && self.accepts(operand, u, y) && agree(read, x, u) ==> agree(observed, self.placed(operand, x, y), self.placed(operand, u, y))
        }
        pub open spec fn reads_only(self, operand: Operand, other: Cases<int>, observed: Option<Integer>, read: Option<Integer>) -> bool {
            forall |x: int, u: int, y: int| other(y) ==> #[trigger] self.reads_alike(operand, observed, read, x, u, y)
        }
        pub open spec fn within_box(self, a: Interval, b: Interval) -> bool {
            forall |x: int, y: int| a.values()(x) && b.values()(y) ==> #[trigger] self.within(x, y)
        }
        pub open spec fn within_corners(self, a: Interval, b: Interval) -> bool {
            &&& self.within(a.lower as int, b.lower as int) && self.within(a.upper as int, b.upper as int)
            &&& self.within(a.lower as int, b.upper as int) && self.within(a.upper as int, b.lower as int)
        }
        pub open spec fn accepts_second(self, y: int) -> bool { (self.divides() ==> 1 <= y) && (self.shifts() ==> 0 <= y) }
        /// An operand at or beyond an end can be infinite. Such a pair must not give NaN.
        pub open spec fn within(self, x: int, y: int) -> bool {
            self.accepts_second(y) && match self {
                Self::Add => modeled(x) || modeled(y) || (x < 0) == (y < 0),
                Self::Sub => modeled(x) || modeled(y) || (x < 0) != (y < 0),
                Self::Mul => (x == 0 ==> modeled(y)) && (y == 0 ==> modeled(x)),
                Self::Div | Self::Rem | Self::Shl | Self::Shr => modeled(x),
                Self::And | Self::Or | Self::Xor => true,
            }
        }
        pub open spec fn exact(self, x: int, y: int) -> int {
            let (a, b) = (x as i128, y as i128);
            match self {
                Self::Add => x + y, Self::Sub => x - y, Self::Mul => x * y,
                Self::Div => rust_div(x, y), Self::Rem => rust_rem(x, y),
                Self::Shl => x * pow2(y as nat), Self::Shr => x / (pow2(y as nat) as int),
                Self::And => (a & b) as int, Self::Or => (a | b) as int, Self::Xor => (a ^ b) as int,
            }
        }
        pub open spec fn least(self) -> spec_fn(int, int) -> int {
            match self {
                Self::Add => |x: int, y: int| absorbing_sum(x, y), Self::Sub => |x: int, y: int| absorbing_sum(x, opposite_end(y)), Self::Mul => |x: int, y: int| absorbing_product(x, y),
                Self::Div => |x: int, y: int| if y >= ceiling() { 0 } else { rust_div(x, max(y, 1)) },
                Self::Rem => |x: int, y: int| if x < 0 { max(x, opposite_end(largest_remainder(y))) } else { 0 },
                Self::Shl => |x: int, y: int| absorbing_product(x, power(y)),
                _ => |x: int, y: int| x / power(y),
            }
        }
        pub open spec fn greatest(self) -> spec_fn(int, int) -> int {
            match self {
                Self::Rem => |x: int, y: int| if x < 0 { 0 } else { min(x, largest_remainder(y)) },
                _ => self.least(),
            }
        }
        pub open spec fn word_results(self, word: Integer, a: Cases<int>, b: Cases<int>) -> Cases<int> {
            |r: int| exists |x: int, y: int| #[trigger] signed_operands(x, y) && a(x) && b(y) && r == self.on_words(word, x, y)
        }
        pub open spec fn on_words(self, word: Integer, x: int, y: int) -> int {
            word.wrapped(self.exact(word.wrapped(x), if self.shifts() { y % 32 } else { word.wrapped(y) }))
        }
        pub open spec fn results(self, a: Cases<int>, b: Cases<int>) -> Cases<int> {
            |r: int| exists |x: int, y: int| #[trigger] self.applies(x, y) && a(x) && b(y) && r == self.exact(x, y)
        }
    }
    impl Operator {
        pub open spec fn rises(self, a: Range, b: Range) -> Cases<int> {
            |d: int| exists |x: int, y: int| a.values()(x) && b.values()(y) && (self.is_bitwise() ==> modeled(x) && modeled(y)) && d == #[trigger] self.exact(x, y) - x
        }
        pub open spec fn stays_below(self, a: Range, b: Range) -> bool {
            &&& self is And || self.depends_on_high_bits() && (b matches Range::Bounds(j) && self.accepts_second(j.lower as int))
            &&& a matches Range::Bounds(i) && 0 <= i.lower
        }
        pub open spec fn rises_at_most(self, a: Range, b: Range, most: Option<i128>) -> bool {
            &&& most matches Some(m) ==> forall |d: int| #[trigger] self.rises(a, b)(d) ==> d <= m
            &&& most is Some ==> forall |x: int, y: int| a.values()(x) && b.values()(y) ==> #[trigger] self.accepts_second_of(x, y)
            &&& self is Add || self is Sub ==> forall |d: int| #[trigger] self.rises(a, b)(d) ==> self.rises(a, b)(match most { Some(m) => m as int, None => d + 1 })
            &&& most is None ==> !self.stays_below(a, b)
        }
        pub open spec fn accepts_second_of(self, x: int, y: int) -> bool { self.accepts_second(y) }
    }
    pub broadcast proof fn ends_give_the_greatest_rise(op: Operator, a: Range, b: Range, most: Option<i128>)
        requires match (op, b) {
            (Operator::Add, Range::Bounds(i)) => most == if i.upper < ceiling() { Some(i.upper) } else { None },
            (Operator::Sub, Range::Bounds(i)) => most == if floor() < i.lower { Some((-i.lower) as i128) } else { None },
            _ => (op is Add || op is Sub) && most is None,
        },
        ensures #[trigger] op.rises_at_most(a, b, most),
    {
        assert forall |d: int| #[trigger] op.rises(a, b)(d) implies {
            let reached = match most { Some(m) => m as int, None => d + 1 };
            (most is Some ==> d <= reached) && op.rises(a, b)(reached)
        } by {
            let reached = match most { Some(m) => m as int, None => d + 1 };
            let (x, y) = choose |x: int, y: int| a.values()(x) && b.values()(y) && d == #[trigger] op.exact(x, y) - x;
            assert(op.exact(x, if op is Add { reached } else { -reached }) - x == reached);
        }
    }
    pub broadcast proof fn parts_do_not_rise(op: Operator, a: Range, b: Range)
        requires op.stays_below(a, b),
        ensures #[trigger] op.rises_at_most(a, b, Some(0)),
    {
        assert forall |x: int, y: int| 0 <= x && op.accepts_second(y) && (op is And ==> modeled(x) && modeled(y)) implies #[trigger] op.exact(x, y) <= x by {
            let (p, q) = (x as i128, y as i128);
            assert(0 <= p ==> p & q <= p) by (bit_vector);
            if op.divides() { quotients_move_toward_zero(x, y); }
            if op is Shr { lemma_pow2_pos(y as nat); lemma_div_nonincreasing(x, pow2(y as nat) as int); }
        }
    }
    impl Precision {
        /// A double saturates in a 64-bit register and wraps in a narrower one.
        pub open spec fn converted(self, r: Integer, v: int) -> int {
            if self is Exact || r.width() < 64 { r.wrapped(v) } else { max(r.range().lower as int, min(v, r.range().upper as int)) }
        }
        pub open spec fn returns(self, exact: int, result: int) -> bool { match self { Self::Double => rounds_to(exact, result), Self::Exact => result == exact } }
        pub open spec fn returned(self, exact: Cases<int>) -> Cases<int> { |r: int| exists |v: int| exact(v) && #[trigger] self.returns(v, r) }
    }
    pub open spec fn around(op: Operator, i: Interval, x: i128, y: i128) -> bool { i.lower <= op.least()(x as int, y as int) && op.greatest()(x as int, y as int) <= i.upper }
    pub open spec fn cornered(op: Operator, a: Interval, b: Interval, i: Interval) -> bool {
        around(op, i, a.lower, b.lower) && around(op, i, a.lower, b.upper) && around(op, i, a.upper, b.lower) && around(op, i, a.upper, b.upper)
    }
    pub open spec fn least_around_results(op: Operator, a: Interval, b: Interval, i: Interval) -> bool {
        !op.is_bitwise() && op.least() == op.greatest() && a.bounded() && b.bounded() ==>
            forall |j: Interval| #[trigger] covers(j.values(), op.results(a.values(), b.values())) ==> i.le(j)
    }
    pub broadcast proof fn image_covers_results(op: Operator, a: Interval, b: Interval, i: Interval)
        requires !op.is_bitwise(), #[trigger] least_around_corners(op, a, b, i), a.opens(), b.opens(),
        ensures covers(i.values(), op.results(a.values(), b.values())),
    {
        shifts_are_monotone_in_each_argument();
        products_are_monotone_in_each_argument();
        quotients_are_monotone_in_each_argument();
        assert(monotone_in_each_argument(op.least()) && monotone_in_each_argument(op.greatest()));
        assert forall |x: int, y: int| #[trigger] op.applies(x, y) && a.values()(x) && b.values()(y) implies i.values()(op.exact(x, y)) by {
            let (p, q) = ((a.lower as int, a.upper as int), (b.lower as int, b.upper as int));
            corners_bound_box(op.least(), p, q, capped(x), capped(y));
            corners_bound_box(op.greatest(), p, q, capped(x), capped(y));
            corners_bound_box(op.least(), p, q, nearest_modeled(x), nearest_modeled(y));
            if op is Add || op is Sub || op is Mul { results_reach_ends(op, x, y); } else { brackets_hold(op, x, y); }
        }
    }
    pub broadcast proof fn division_stays_within_the_dividend(op: Operator, a: Interval, b: Interval, i: Interval)
        requires op.divides(), a.bounded(), #[trigger] least_around_corners(op, a, b, i), op.within_corners(a, b),
        ensures i.le(Interval { lower: min(a.lower as int, 0) as i128, upper: max(a.upper as int, 0) as i128 }),
    {
        let hull = Interval { lower: min(a.lower as int, 0) as i128, upper: max(a.upper as int, 0) as i128 };
        assert forall |x: i128, y: i128| (x == a.lower || x == a.upper) && (y == b.lower || y == b.upper) implies #[trigger] around(op, hull, x, y) by {
            quotients_move_toward_zero(x as int, max(y as int, 1));
        }
        assert(cornered(op, a, b, hull));
    }
    proof fn quotients_move_toward_zero(x: int, y: int)
        requires 1 <= y,
        ensures between(0, rust_div(x, y), x), between(0, rust_rem(x, y), x), -y < rust_rem(x, y) < y,
    {
        let v = abs(x) as int;
        lemma_div_is_ordered_by_denominator(v, 1, y);
        lemma_div_pos_is_pos(v, y);
        lemma_mod_bound(v, y);
        lemma_mod_decreases(v as nat, y as nat);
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
    pub broadcast proof fn quotients_by_powers_stay_bounded(x: int, y: int)
        ensures 1 <= power(y) <= ceiling(), between(x, #[trigger] (x / power(y)), if x < 0 { -1int } else { 0 }),
    {
        powers_are_ordered(y, y);
        floors_are_ordered(x, power(y), power(y));
    }
    pub broadcast proof fn powers_are_bounded(y: int)
        ensures 1 <= #[trigger] power(y) <= ceiling(),
    {
        powers_are_ordered(y, y);
    }
    proof fn powers_are_ordered(y: int, z: int)
        requires y <= z,
        ensures 1 <= power(y) <= power(z) <= ceiling(), if z < 127 { power(z) < ceiling() } else { ceiling() < pow2(z as nat) },
    {
        let (a, b) = (max(y, 0) as nat, max(z, 0) as nat);
        lemma2_to64();
        lemma2_to64_rest();
        lemma_pow2_adds(63, 64);
        assert(pow2(127) == ceiling() + 1);
        lemma_pow2_unfold(127);
        lemma_pow2_pos(a);
        if a < b { lemma_pow2_strictly_increases(a, b); }
        if a < 126 { lemma_pow2_strictly_increases(a, 126); }
        if b < 126 { lemma_pow2_strictly_increases(b, 126); }
        if 127 < b { lemma_pow2_strictly_increases(127, b); }
    }
    proof fn floors_mirror(x: int, d: int)
        requires 0 < d,
        ensures x / d == -1 - (-1 - x) / d,
    {
        lemma_fundamental_div_mod(-1 - x, d);
        lemma_mod_bound(-1 - x, d);
        assert(x == d * (-1 - (-1 - x) / d) + (d - 1 - (-1 - x) % d)) by (nonlinear_arith) requires -1 - x == d * ((-1 - x) / d) + (-1 - x) % d;
        lemma_fundamental_div_mod_converse(x, d, -1 - (-1 - x) / d, d - 1 - (-1 - x) % d);
    }
    proof fn floors_are_ordered(x: int, d: int, e: int)
        requires 0 < d <= e,
        ensures between(x / d, x / e, if x < 0 { -1int } else { 0 }), between(x, x / d, if x < 0 { -1int } else { 0 }),
    {
        floors_mirror(x, d);
        floors_mirror(x, e);
        let v = if x < 0 { -1 - x } else { x };
        lemma_div_is_ordered_by_denominator(v, d, e);
        lemma_div_is_ordered_by_denominator(v, 1, d);
        lemma_div_pos_is_pos(v, d);
        lemma_div_pos_is_pos(v, e);
    }
    proof fn shifts_are_monotone_in_each_argument() ensures monotone_in_each_argument(Operator::Shl.least()), monotone_in_each_argument(Operator::Shr.least()) {
        let (f, g) = (Operator::Shl.least(), Operator::Shr.least());
        let product = |x: int, y: int| absorbing_product(x, y);
        products_are_monotone_in_each_argument();
        assert forall |a: int, x: int, b: int, y: int| between(a, x, b) implies #[trigger] between(f(a, y), f(x, y), f(b, y)) by {
            assert(between(product(a, power(y)), product(x, power(y)), product(b, power(y))));
        }
        assert forall |x: int, a: int, y: int, b: int| between(a, y, b) implies #[trigger] between(f(x, a), f(x, y), f(x, b)) by {
            if a <= b { powers_are_ordered(a, y); powers_are_ordered(y, b); } else { powers_are_ordered(b, y); powers_are_ordered(y, a); }
            assert(between(product(x, power(a)), product(x, power(y)), product(x, power(b))));
        }
        assert forall |a: int, x: int, b: int, y: int| between(a, x, b) implies #[trigger] between(g(a, y), g(x, y), g(b, y)) by {
            powers_are_ordered(y, y);
            if a <= b { lemma_div_is_ordered(a, x, power(y)); lemma_div_is_ordered(x, b, power(y)); } else { lemma_div_is_ordered(b, x, power(y)); lemma_div_is_ordered(x, a, power(y)); }
        }
        assert forall |x: int, a: int, y: int, b: int| between(a, y, b) implies #[trigger] between(g(x, a), g(x, y), g(x, b)) by {
            if a <= b { powers_are_ordered(a, y); powers_are_ordered(y, b); floors_are_ordered(x, power(a), power(y)); floors_are_ordered(x, power(y), power(b)); }
            else { powers_are_ordered(b, y); powers_are_ordered(y, a); floors_are_ordered(x, power(b), power(y)); floors_are_ordered(x, power(y), power(a)); }
        }
    }
    proof fn quotients_are_ordered(a: int, x: int, y: int, z: int)
        ensures ({
            let f = Operator::Div.least();
            &&& a <= x && y == z ==> f(a, y) <= f(x, y)
            &&& a == x && y <= z ==> between(0, f(a, z), f(a, y))
        }),
    {
        let (p, q) = (max(y, 1), max(z, 1));
        quotients_move_toward_zero(a, p); quotients_move_toward_zero(x, p); quotients_move_toward_zero(a, q);
        if a <= x && y == z {
            if a >= 0 { lemma_div_is_ordered(a, x, p); }
            if x < 0 { lemma_div_is_ordered(-x, -a, p); }
        }
        if a == x && y <= z { lemma_div_is_ordered_by_denominator(abs(a) as int, p, q); }
    }
    pub broadcast proof fn negative_factors_of_zero(op: Operator, a: Range, b: Range)
        ensures
            #[trigger] op.returns_negative_zero(a, b) ==> op.signs_a_zero(a, b),
            a.nonempty() && b.nonempty() && op.signs_a_zero(a, b) ==> op.returns_negative_zero(a, b),
    {
        let some = |r: Range| match r { Range::Bounds(i) => i.lower as int, _ => -1 };
        assert(forall |x: int, y: int| #[trigger] op.negative_zero(x, y) ==> op is Rem && x < 0 || op is Mul && (x < 0 && y == 0 || y < 0 && x == 0)) by { signs(); }
        assert(op is Rem && some(a) < 0 ==> op.negative_zero(some(a), some(b)));
        assert(op is Mul && some(a) < 0 ==> op.negative_zero(some(a), 0)) by { signs(); }
        assert(op is Mul && some(b) < 0 ==> op.negative_zero(0, some(b))) by { signs(); }
    }
    proof fn signs() ensures forall |x: int, y: int| #[trigger] (x * y) == 0 <==> x == 0 || y == 0 {
        assert forall |x: int, y: int| #[trigger] (x * y) == 0 <==> x == 0 || y == 0 by { signed(x, y); }
    }
    pub broadcast proof fn registers_compute(op: Operator, r: Integer, a: Range, b: Range, precision: Precision, observed: ObservedBits, i: Interval)
        requires
            op.returns_integers(precision), #[trigger] covers(i.values(), op.results(a.known_integers(precision).values(), b.known_integers(precision).values())),
            (a.known_integers(precision) matches Range::Bounds(x) && b.known_integers(precision) matches Range::Bounds(y) && op.within_box(x, y) && (op.shifts() ==> y.upper < r.width())
                && (op.stays_between_operands() ==> op.holds_operands(r, Range::Bounds(x), Range::Bounds(y)) && (precision is Double ==> x.le(Interval::CONSECUTIVE_DOUBLES) && y.le(Interval::CONSECUTIVE_DOUBLES)))),
            !op.stays_between_operands() ==> (precision is Double ==> i.le(Interval::CONSECUTIVE_DOUBLES)) && (observed is All ==> i.le(r.range())),
            precision is Double && r.width() == 64 ==> a.held_in(r.range()) && b.held_in(r.range()),
            precision is Double && observed is All ==> !op.returns_negative_zero(a, b),
        ensures #[trigger] op.computed_by(r, a, b, precision, observed),
    {
        assert forall |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) implies #[trigger] op.returned_by(r, precision, observed, x, y) by {
            knowing_integers_keeps_values(a, precision);
            knowing_integers_keeps_values(b, precision);
            assert(op.within(x, y));
            assert(op.applies(x, y));
            assert(op.results(a.values(), b.values())(op.exact(x, y)));
            wrapped_operands_give_wrapped_results(op, r, x, y);
            r.wrapping_keeps_values_in_range(op.exact(x, y));
            r.wrapping_keeps_values_in_range(x); r.wrapping_keeps_values_in_range(y);
            if op.stays_between_operands() { registers_hold_results(op, r, x, y); }
        }
    }
    pub broadcast proof fn registers_keep_low_bits(op: Operator, r: Integer, a: Range, b: Range)
        requires !op.depends_on_high_bits(), op.shifts() ==> (b matches Range::Bounds(y) && 0 <= y.lower && y.upper < r.width()),
        ensures #[trigger] op.computed_by(r, a, b, Precision::Exact, ObservedBits::Low),
    {
        assert forall |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) implies #[trigger] op.returned_by(r, Precision::Exact, ObservedBits::Low, x, y) by {
            wrapped_operands_give_wrapped_results(op, r, x, y);
        }
    }
    proof fn registers_hold_results(op: Operator, r: Integer, x: int, y: int)
        requires
            op.stays_between_operands(), op.applies(x, y),
            r.range().values()(x) && r.range().values()(y) || op is And && (0 <= x && r.range().values()(x) || 0 <= y && r.range().values()(y)),
        ensures r.range().values()(op.exact(x, y)),
    {
        if op.divides() { quotients_move_toward_zero(x, y); }
        if op is Shr { lemma_pow2_pos(y as nat); floors_are_ordered(x, pow2(y as nat) as int, pow2(y as nat) as int); }
        if r.range().values()(x) && r.range().values()(y) { registers_are_closed(r, x as i128, y as i128); }
        let (a, b) = (x as i128, y as i128);
        assert((a >= 0 ==> 0 <= a & b && a & b <= a) && (b >= 0 ==> 0 <= a & b && a & b <= b)) by (bit_vector);
    }
    pub open spec fn spread(bits: u128, by: u32) -> u128 { bits | bits >> by }
    pub broadcast proof fn spread_bits_fill(v: u128)
        requires v <= i128::MAX as u128,
        ensures ({
            let ones = #[trigger] spread(spread(spread(spread(spread(spread(spread(v, 1), 2), 4), 8), 16), 32), 64);
            v <= ones <= i128::MAX as u128 && filled(ones as i128) && forall |m: i128| v <= m && #[trigger] filled(m) ==> ones <= m
        }),
    {
        let ones = spread(spread(spread(spread(spread(spread(spread(v, 1), 2), 4), 8), 16), 32), 64);
        let (a, b, c) = (v | v >> 1u32, spread(v | v >> 1u32, 2), spread(spread(v | v >> 1u32, 2), 4));
        let (d, e, f) = (spread(c, 8), spread(spread(c, 8), 16), spread(spread(spread(c, 8), 16), 32));
        assert(v <= ones && ones <= 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 && ones & add(ones, 1) == 0) by (bit_vector)
            requires v <= 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128, a == v | v >> 1u32, b == a | a >> 2u32, c == b | b >> 4u32, d == c | c >> 8u32, e == d | d >> 16u32, f == e | e >> 32u32, ones == f | f >> 64u32;
        assert forall |m: i128| v <= m && #[trigger] filled(m) implies ones <= m by {
            let m = m as u128;
            assert(ones <= m) by (bit_vector)
                requires v <= m, m & add(m, 1) == 0, a == v | v >> 1u32, b == a | a >> 2u32, c == b | b >> 4u32, d == c | c >> 8u32, e == d | d >> 16u32, f == e | e >> 32u32, ones == f | f >> 64u32;
        }
    }
    pub broadcast proof fn signs_split_results(op: Operator, a: Interval, b: Interval, v: int)
        requires #[trigger] op.results(a.values(), b.values())(v),
        ensures
            op.results(a.negatives().values(), b.values())(v) || op.results(a.nonnegatives().values(), b.values())(v),
            op.results(a.values(), b.negatives().values())(v) || op.results(a.values(), b.nonnegatives().values())(v),
    {
        let (x, y) = choose |x: int, y: int| #[trigger] op.applies(x, y) && a.values()(x) && b.values()(y) && v == op.exact(x, y);
        assert(if x < 0 { a.negatives().values()(x) } else { a.nonnegatives().values()(x) });
        assert(if y < 0 { b.negatives().values()(y) } else { b.nonnegatives().values()(y) });
    }
    pub open spec fn magnitude(v: i128) -> int { if v < 0 { -1 - v } else { v as int } }
    pub open spec fn bounded_by_magnitudes(x: i128, y: i128, m: i128) -> bool {
        let (p, q) = (magnitude(x), magnitude(y));
        match (x < 0, y < 0) {
            (false, false) => 0 <= x & y <= min(p, q) && max(p, q) <= x | y <= m && 0 <= x ^ y <= m,
            (false, true) => 0 <= x & y <= p && -1 - q <= x | y <= -1 && -1 - m <= x ^ y <= -1,
            (true, false) => 0 <= x & y <= q && -1 - p <= x | y <= -1 && -1 - m <= x ^ y <= -1,
            (true, true) => -1 - m <= x & y <= -1 - max(p, q) && -1 - min(p, q) <= x | y <= -1 && 0 <= x ^ y <= m,
        }
    }
    pub broadcast proof fn magnitudes_bound_bits(op: Operator, x: int, y: int, m: i128)
        requires #[trigger] op.applies(x, y), #[trigger] filled(m), magnitude(x as i128) <= m, magnitude(y as i128) <= m,
        ensures bounded_by_magnitudes(x as i128, y as i128, m),
    {
        let (x, y, p, q, n) = (x as i128, y as i128, magnitude(x as i128) as i128, magnitude(y as i128) as i128, (-1 - m) as i128);
        assert(p == if x < 0 { !x } else { x } && q == if y < 0 { !y } else { y } && n == !m) by {
            assert(!x == sub(-1i128, x) && !y == sub(-1i128, y) && !m == sub(-1i128, m)) by (bit_vector);
        }
        assert(!p == sub(-1i128, p) && !q == sub(-1i128, q)) by (bit_vector);
        assert(match (x < 0, y < 0) {
            (false, false) => 0 <= x & y && x & y <= p && x & y <= q && p <= x | y && q <= x | y && x | y <= m && 0 <= x ^ y && x ^ y <= m,
            (false, true) => 0 <= x & y && x & y <= p && !q <= x | y && x | y <= !0i128 && n <= x ^ y && x ^ y <= !0i128,
            (true, false) => 0 <= x & y && x & y <= q && !p <= x | y && x | y <= !0i128 && n <= x ^ y && x ^ y <= !0i128,
            (true, true) => n <= x & y && x & y <= x && x & y <= y && x <= x | y && y <= x | y && x | y <= !0i128 && 0 <= x ^ y && x ^ y <= m,
        }) by (bit_vector)
            requires m >= 0, m as u128 & add(m as u128, 1) == 0, p == if x < 0 { !x } else { x }, q == if y < 0 { !y } else { y }, n == !m, p <= m, q <= m;
        assert(!0i128 == -1) by (bit_vector);
    }
    pub broadcast proof fn register_ends_are_filled(r: Integer)
        ensures filled(#[trigger] r.range().upper), r.range().lower == 0 || r.range().lower == -1 - r.range().upper,
    {
        registers_are_closed(r, 0, 0);
    }
    pub broadcast proof fn counts_exceed_registers(op: Operator, r: Integer, a: Range, b: Range, precision: Precision, observed: ObservedBits)
        requires op.shifts(), a is Bounds, a.nonempty(), b.nonempty(), (b matches Range::Bounds(counts) && (counts.lower < 0 || 64 <= counts.upper)),
        ensures !#[trigger] op.computed_by(r, a, b, precision, observed),
    {
        let (x, y) = match (a, b) { (Range::Bounds(p), Range::Bounds(q)) => (p.lower as int, if q.lower < 0 { q.lower as int } else { q.upper as int }), _ => arbitrary() };
        assert(a.values()(x) && b.values()(y));
        assert(!op.returned_by(r, precision, observed, x, y));
    }
    proof fn registers_are_closed(r: Integer, x: i128, y: i128)
        requires r.range().lower <= x <= r.range().upper, r.range().lower <= y <= r.range().upper,
        ensures
            r.range().lower <= x & y <= r.range().upper, r.range().lower <= x | y <= r.range().upper, r.range().lower <= x ^ y <= r.range().upper,
            filled(r.range().upper),
    {
        let (lower, upper) = (r.range().lower, r.range().upper);
        assert(0x7fu128 & 0x80u128 == 0 && 0xffu128 & 0x100u128 == 0 && 0x7fffu128 & 0x8000u128 == 0 && 0xffffu128 & 0x1_0000u128 == 0) by (bit_vector);
        assert(0x7fff_ffffu128 & 0x8000_0000u128 == 0 && 0xffff_ffffu128 & 0x1_0000_0000u128 == 0) by (bit_vector);
        assert(0x7fff_ffff_ffff_ffffu128 & 0x8000_0000_0000_0000u128 == 0 && 0xffff_ffff_ffff_ffffu128 & 0x1_0000_0000_0000_0000u128 == 0) by (bit_vector);
        assert(lower <= x & y <= upper && lower <= x | y <= upper && lower <= x ^ y <= upper) by (bit_vector)
            requires upper >= 0, upper as u128 & add(upper as u128, 1) == 0, lower == 0 || lower == !upper, lower <= x <= upper, lower <= y <= upper;
    }
    proof fn wrapped_operands_give_wrapped_results(op: Operator, r: Integer, x: int, y: int)
        requires
            modeled(x), modeled(y), op.within(x, y), op.shifts() ==> y < r.width(),
            op.depends_on_high_bits() ==> r.range().values()(x) && r.range().values()(y),
        ensures r.wrapped(op.exact(r.wrapped(x), r.wrapped(y))) == r.wrapped(op.exact(x, y)),
    {
        r.wrapping_keeps_values_in_range(x); r.wrapping_keeps_values_in_range(y);
        r.wrapping_keeps_values_in_range(r.wrapped(x)); r.wrapping_keeps_values_in_range(r.wrapped(y));
        if !op.depends_on_high_bits() {
            low_bits_decide_low_bits(op, Operand::Left, r, r.wrapped(x), x, r.wrapped(y));
            if op is Shl { assert(r.wrapped(y) == y); } else { low_bits_decide_low_bits(op, Operand::Right, r, r.wrapped(y), y, x); }
        }
    }
    proof fn low_bits_decide_low_bits(op: Operator, operand: Operand, r: Integer, x: int, u: int, y: int)
        requires !op.depends_on_high_bits(), op is Shl ==> operand is Left, op.is_bitwise() ==> modeled(x) && modeled(u) && modeled(y), r.wrapped(x) == r.wrapped(u),
        ensures r.wrapped(op.placed(operand, x, y)) == r.wrapped(op.placed(operand, u, y)),
    {
        let (m, p) = (r.patterns(), pow2(y as nat) as int);
        r.wrapping_keeps_residues(x); r.wrapping_keeps_residues(u);
        lemma_add_mod_noop(x, y, m); lemma_add_mod_noop(u, y, m);
        lemma_sub_mod_noop(x, y, m); lemma_sub_mod_noop(u, y, m); lemma_sub_mod_noop(y, x, m); lemma_sub_mod_noop(y, u, m);
        lemma_mul_mod_noop(x, y, m); lemma_mul_mod_noop(u, y, m); lemma_mul_is_commutative(x, y); lemma_mul_is_commutative(u, y);
        lemma_mul_mod_noop_left(x, p, m); lemma_mul_mod_noop_left(u, p, m);
        if op.is_bitwise() {
            equal_residues_combine_alike(r, x as i128, y as i128, u as i128, y as i128);
            equal_residues_combine_alike(r, y as i128, x as i128, y as i128, u as i128);
        }
        r.equal_residues_wrap_alike(op.placed(operand, x, y), op.placed(operand, u, y));
    }
    pub broadcast proof fn low_bits_suffice(op: Operator, operand: Operand, other: Range, r: Integer)
        requires !op.depends_on_high_bits(), op is Shl ==> operand is Left,
        ensures #[trigger] op.reads_only(operand, other.values(), Some(r), Some(r)),
    {
        assert forall |x: int, u: int, y: int| other.values()(y) implies #[trigger] op.reads_alike(operand, Some(r), Some(r), x, u, y) by {
            if op.accepts(operand, x, y) && op.accepts(operand, u, y) && r.wrapped(x) == r.wrapped(u) { low_bits_decide_low_bits(op, operand, r, x, u, y); }
        }
    }
    pub broadcast proof fn masks_hide_high_bits(operand: Operand, other: Range, observed: Option<Integer>, r: Integer)
        requires other.masks(r),
        ensures #[trigger] Operator::And.reads_only(operand, other.values(), observed, Some(r)),
    {
        let op = Operator::And;
        assert forall |x: int, u: int, y: int| other.values()(y) implies #[trigger] op.reads_alike(operand, observed, Some(r), x, u, y) by {
            if op.accepts(operand, x, y) && op.accepts(operand, u, y) && r.wrapped(x) == r.wrapped(u) {
                low_bits_decide_low_bits(op, operand, r, x, u, y);
                let (a, b, c) = (x as i128, u as i128, y as i128);
                assert(c >= 0 ==> 0 <= a & c && a & c <= c && 0 <= b & c && b & c <= c && a & c == c & a && b & c == c & b) by (bit_vector);
                r.wrapping_keeps_values_in_range(op.exact(x, y));
                r.wrapping_keeps_values_in_range(op.exact(u, y));
            }
        }
    }
    pub broadcast proof fn high_bits_reach_low_bits(op: Operator, operand: Operand, r: Integer)
        requires op.depends_on_high_bits() || op is Shl && operand is Right,
        ensures !#[trigger] op.reads_only(operand, Range::Unknown.values(), Some(r), Some(r)),
    {
        let m = r.patterns();
        let (x, u, y) = match (op, operand) {
            (Operator::Div, Operand::Left) => (0, m, 2),
            (Operator::Rem, Operand::Left) => (0, m, 3),
            (Operator::Shr, Operand::Left) => (0, m, 1),
            (Operator::Div | Operator::Rem, Operand::Right) => (1, 1 + m, 1),
            _ => (0, m, 1),
        };
        let (all, rest) = (pow2(m as nat) as int, pow2((m - r.width()) as nat) as int);
        lemma2_to64();
        lemma2_to64_rest();
        lemma_pow2_strictly_increases(0, m as nat);
        lemma_basic_div(1, all); lemma_basic_div(1, 1 + m); lemma_small_mod(1, (1 + m) as nat); lemma_div_basics(1);
        lemma_pow2_adds((m - r.width()) as nat, r.width());
        assert(pow2(r.width()) == m);
        assert(all == rest * m);
        lemma_mod_multiples_basic(rest, m);
        lemma_mod_multiples_vanish(1, x, m);
        r.equal_residues_wrap_alike(x, u);
        let (p, q) = (op.placed(operand, x, y), op.placed(operand, u, y));
        r.wrapping_keeps_residues(p); r.wrapping_keeps_residues(q);
        assert(m >= 256 && m % 2 == 0 && m % 3 == 1 && m / 2 < m);
        lemma_small_mod(0, m as nat); lemma_small_mod(1, m as nat); lemma_small_mod((m / 2) as nat, m as nat);
        assert(if (op is Div || op is Shr) && operand is Left { p == 0 && q == m / 2 } else if op is Rem { p == 0 && q == 1 } else { p == 1 && q % m == 0 });
        assert(p % m != q % m);
        assert(Range::Unknown.values()(y));
        assert(!op.reads_alike(operand, Some(r), Some(r), x, u, y));
    }
    pub open spec fn low_bits(r: Integer, v: i128) -> u128 { v as u128 & low_bits_mask(r.width()) as u128 }
    proof fn residues_are_low_bits(r: Integer, v: i128) ensures low_bits(r, v) == v as int % r.patterns() {
        let turns = pow2((128 - r.width()) as nat) as int;
        lemma2_to64();
        lemma2_to64_rest();
        lemma_pow2_adds(64, 64);
        lemma_pow2_adds(r.width(), (128 - r.width()) as nat);
        assert(pow2(r.width()) == r.patterns());
        assert(v < 0 ==> v as u128 == v + 0x1_0000_0000_0000_0000_0000_0000_0000_0000) by (bit_vector);
        lemma_mod_multiples_vanish(turns, v as int, r.patterns());
        lemma_u128_low_bits_mask_is_mod(v as u128, r.width());
    }
    proof fn equal_residues_combine_alike(r: Integer, x: i128, y: i128, u: i128, v: i128)
        requires x as int % r.patterns() == u as int % r.patterns(), y as int % r.patterns() == v as int % r.patterns(),
        ensures
            (x & y) as int % r.patterns() == (u & v) as int % r.patterns(),
            (x | y) as int % r.patterns() == (u | v) as int % r.patterns(),
            (x ^ y) as int % r.patterns() == (u ^ v) as int % r.patterns(),
    {
        residues_are_low_bits(r, x); residues_are_low_bits(r, y); residues_are_low_bits(r, u); residues_are_low_bits(r, v);
        residues_are_low_bits(r, x & y); residues_are_low_bits(r, u & v);
        residues_are_low_bits(r, x | y); residues_are_low_bits(r, u | v);
        residues_are_low_bits(r, x ^ y); residues_are_low_bits(r, u ^ v);
        let m = low_bits_mask(r.width()) as u128;
        assert((x & y) as u128 & m == (u & v) as u128 & m && (x | y) as u128 & m == (u | v) as u128 & m && (x ^ y) as u128 & m == (u ^ v) as u128 & m) by (bit_vector)
            requires x as u128 & m == u as u128 & m, y as u128 & m == v as u128 & m;
    }
    pub broadcast proof fn computing_registers_hold_results(op: Operator, r: Integer, a: Range, b: Range, precision: Precision, observed: ObservedBits)
        requires a is Bounds, b is Bounds, a.nonempty(), b.nonempty(), #[trigger] op.computed_by(r, a, b, precision, observed), op.stays_between_operands() ==> (a matches Range::Bounds(p) && b matches Range::Bounds(q) && p.le(r.range()) && q.le(r.range())),
        ensures
            (a matches Range::Bounds(p) && b matches Range::Bounds(q) && op.within_box(p, q) && {
                &&& precision is Double || observed is All || op.stays_between_operands() ==> op.stays_bounded(p, q)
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
            &&& observed is All || op.stays_between_operands() ==> r.range().values()(v)
        } by {
            let (x, y) = choose |x: int, y: int| #[trigger] op.applies(x, y) && p.values()(x) && q.values()(y) && v == op.exact(x, y);
            assert(op.returned_by(r, precision, observed, x, y));
            if op.stays_between_operands() { registers_hold_results(op, r, x, y); }
            r.wrapping_keeps_values_in_range(op.exact(r.wrapped(x), r.wrapped(y)));
        }
        let results = op.results(p.values(), q.values());
        assert(r.range().bounded() && Interval::CONSECUTIVE_DOUBLES.bounded());
        assert(observed is All || op.stays_between_operands() ==> covers(r.range().values(), results));
        assert(precision is Double ==> covers(Interval::CONSECUTIVE_DOUBLES.values(), results));
        assert(op.returned_by(r, precision, observed, p.lower as int, q.lower as int) && op.returned_by(r, precision, observed, p.upper as int, q.upper as int));
        if precision is Double && observed is All && op.returns_negative_zero(a, b) {
            let (x, y) = choose |x: int, y: int| modeled(x) && modeled(y) && a.values()(x) && b.values()(y) && #[trigger] op.negative_zero(x, y);
            assert(op.returned_by(r, precision, observed, x, y));
        }
    }
    pub broadcast proof fn bounded_results_have_ends(op: Operator, a: Interval, b: Interval, i: Interval)
        requires !op.is_bitwise(), #[trigger] least_around_corners(op, a, b, i), op.stays_bounded(a, b),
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
        requires op is Add || op is Sub || op is Mul || op is Shl, a.nonempty(), b.nonempty(), #[trigger] op.brackets(a, b, i), #[trigger] op.computed_by(r, a, b, precision, observed),
        ensures
            observed is All ==> i.le(r.range()),
            precision is Double ==> i.le(Interval::CONSECUTIVE_DOUBLES),
    {
        assert(op.least() == op.greatest());
        computing_registers_hold_results(op, r, a, b, precision, observed);
    }
    pub open spec fn held_by(range: Range, limits: Interval) -> Range { if range.held_in(limits) { range } else { Range::Bounds(limits) } }
    pub broadcast proof fn words_hold_results(op: Operator, word: Integer, a: Range, b: Range, left: Range, right: Range, exact: Range)
        requires
            op.shifts() || op.is_bitwise() || op is Mul, word.width() == 32, #[trigger] covers(exact.values(), op.results(left.values(), right.values())),
            left == held_by(a, word.range()), right == held_by(b, if op.shifts() { Interval { lower: 0, upper: 31 } } else { word.range() }),
        ensures covers(held_by(exact, word.range()).values(), #[trigger] op.word_results(word, a.values(), b.values())),
    {
        assert forall |r: int| #[trigger] op.word_results(word, a.values(), b.values())(r) implies held_by(exact, word.range()).values()(r) by {
            let (x, y) = choose |x: int, y: int| #[trigger] signed_operands(x, y) && a.values()(x) && b.values()(y) && r == op.on_words(word, x, y);
            let (u, v) = (word.wrapped(x), if op.shifts() { y % 32 } else { word.wrapped(y) });
            word.wrapping_keeps_values_in_range(x);
            word.wrapping_keeps_values_in_range(y);
            assert(left.values()(u) && right.values()(v));
            assert(op.applies(u, v));
            assert(op.results(left.values(), right.values())(op.exact(u, v)));
            word.wrapping_keeps_values_in_range(op.exact(u, v));
        }
    }
    proof fn results_reach_ends(op: Operator, x: int, y: int)
        requires op is Add || op is Sub || op is Mul, op.within(x, y),
        ensures ({
            let (end, nearest, result) = (op.least()(capped(x), capped(y)), op.least()(nearest_modeled(x), nearest_modeled(y)), op.exact(x, y));
            end == capped(result) || end == ceiling() && nearest <= result || end == floor() && result <= nearest
        }),
    {
        let (u, v) = (nearest_modeled(x), nearest_modeled(y));
        signed(x, y);
        signed(u, v);
        if op is Mul && x != 0 && y != 0 {
            assert(if (x < 0) == (y < 0) { u * v <= x * y } else { x * y <= u * v }) by (nonlinear_arith)
                requires x != 0, y != 0, between(0, u, x), between(0, v, y), u != 0, v != 0;
        }
    }
    proof fn brackets_hold(op: Operator, x: int, y: int)
        requires op.applies(x, y), !op.is_bitwise(), modeled(x) && modeled(y) || op.depends_on_high_bits() || op is Shl,
        ensures op.least()(capped(x), capped(y)) <= capped(op.exact(x, y)) <= op.greatest()(capped(x), capped(y)),
    {
        match op {
            Operator::Add | Operator::Sub => {}
            Operator::Mul => signed(x, y),
            Operator::Shl | Operator::Shr => {
                let p = pow2(y as nat) as int;
                powers_are_ordered(y, y);
                lemma_pow2_pos(y as nat);
                signed(x, p);
                floors_are_ordered(x, p, p);
                if y >= 127 {
                    if x > 0 { lemma_mul_inequality(1, x, p); }
                    if x < 0 { lemma_mul_inequality(x, -1, p); }
                    floors_mirror(x, p); floors_mirror(x, ceiling());
                    let v = if x < 0 { -1 - x } else { x };
                    lemma_basic_div(v, p); lemma_basic_div(v, ceiling());
                }
            }
            Operator::Div | Operator::Rem => {
                quotients_move_toward_zero(x, y);
                if y >= ceiling() { lemma_basic_div(abs(x) as int, y); lemma_small_mod(abs(x), y as nat); }
            }
            _ => {}
        }
    }
    proof fn products_are_monotone_in_each_argument() ensures monotone_in_each_argument(|x: int, y: int| absorbing_product(x, y)) {
        assert forall |a: int, x: int, b: int, y: int| between(a, x, b) implies #[trigger] between(absorbing_product(a, y), absorbing_product(x, y), absorbing_product(b, y)) by {
            ordered(a, x, y); ordered(x, b, y); ordered(b, x, y); ordered(x, a, y);
        }
        assert forall |x: int, a: int, y: int, b: int| between(a, y, b) implies #[trigger] between(absorbing_product(x, a), absorbing_product(x, y), absorbing_product(x, b)) by {
            ordered(a, y, x); ordered(y, b, x); ordered(b, y, x); ordered(y, a, x);
            lemma_mul_is_commutative(x, a);
            lemma_mul_is_commutative(x, y);
            lemma_mul_is_commutative(x, b);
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
    pub broadcast proof fn corners_bound_operands(op: Operator, a: Interval, b: Interval, i: Interval)
        requires op.within_corners(a, b), #[trigger] least_around_corners(op, a, b, i), i != Interval::FULL, a.opens(), b.opens(),
        ensures op.within_box(a, b),
    {
        assert forall |x: int, y: int| a.values()(x) && b.values()(y) implies #[trigger] op.within(x, y) by { signs(); }
    }
    pub broadcast proof fn smaller_operands_give_fewer_results(op: Operator, a: Interval, b: Interval, p: Interval, q: Interval)
        requires covers(p.values(), a.values()), covers(q.values(), b.values()),
        ensures covers(#[trigger] op.results(p.values(), q.values()), #[trigger] op.results(a.values(), b.values())),
    {}
    pub open spec fn least_around_corners(op: Operator, a: Interval, b: Interval, i: Interval) -> bool {
        cornered(op, a, b, i) && forall |j: Interval| #[trigger] cornered(op, a, b, j) ==> i.le(j)
    }
    pub broadcast proof fn exact_results_include_corners(op: Operator, a: Interval, b: Interval, j: Interval)
        requires
            !op.is_bitwise(), op.least() == op.greatest(), a.bounded(), b.bounded(), op.within_box(a, b),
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
            !op.is_bitwise(), op.least() == op.greatest(), a.bounded(), b.bounded(), op.within_box(a, b), a.values()(x as int), b.values()(y as int),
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
