use crate::{numeric::{doubles, is_end}, law::{Cases, Order, between, covers, least}};
pub use model::*;
verus! {
broadcast use { vstd::bits::lemma_u128_shl_is_mul, Integer::wraps, laws::products, laws::quotients, laws::powers, laws::reduced, laws::boxes, laws::fills, laws::bits, laws::parts, laws::registers_hold, laws::congruent, laws::masks_hide };
pub mod model {
    use super::*;
    pub use vstd::{arithmetic::{div_mod::{rust_div, rust_rem}, power2::pow2}, math::{abs, max, min}};
    pub open spec fn floor() -> int { i128::MIN as int }
    pub open spec fn ceiling() -> int { i128::MAX as int }
    pub open spec fn modeled(v: int) -> bool { -ceiling() < v < ceiling() }
    pub open spec fn far(margin: int, end: i128, v: int) -> bool { if end == ceiling() { margin < v } else if end == floor() { v < -margin } else { v == end } }
    pub open spec fn point(v: int) -> Interval { let end = min(max(floor(), v), ceiling()) as i128; Interval { lower: end, upper: end } }
    pub open spec fn single(out: Option<i128>) -> Option<Interval> { match out { Some(v) => Some(point(v as int)), None => None } }
    pub open spec fn all_ones(m: i128) -> bool { m >= 0 && m as u128 & add(m as u128, 1) == 0 }
    pub open spec fn rounds_to(v: int, double: int) -> bool {
        let end = doubles().upper;
        if v < -end { double <= -end } else if v > end { end <= double } else { double == v }
    }
    pub open spec fn agree(bits: Option<Integer>, x: int, y: int) -> bool { match bits { Some(r) => r.wrapped(x) == r.wrapped(y), None => x == y } }
    impl Order for Range {
        open spec fn le(self, b: Self) -> bool {
            match (self, b) { (Self::Bottom, _) | (_, Self::Unknown) => true, (Self::Bounds(x), Self::Bounds(y)) => x.le(y), _ => false }
        }
        proof fn ordered(self, b: Self, c: Self) {}
    }
    impl Precision {
        pub open spec fn converted(self, r: Integer, v: int) -> int {
            if self is Exact || r.bits() < 64 { r.wrapped(v) } else { max(r.limits().lower as int, min(v, r.limits().upper as int)) }
        }
        pub open spec fn returns(self, v: int, r: int) -> bool { if self is Double { rounds_to(v, r) } else { r == v } }
    }
    impl Interval {
        pub open spec fn values(self) -> Cases<int> { |v: int| (self.lower == floor() || self.lower <= v) && (self.upper == ceiling() || v <= self.upper) }
        pub open spec fn is_finite(self) -> bool { modeled(self.lower as int) && modeled(self.upper as int) && self.lower <= self.upper }
        pub open spec fn opens(self) -> bool { self.lower < ceiling() && floor() < self.upper && self.lower != -ceiling() && self.upper != -ceiling() }
        pub open spec fn ends_at(self, v: int) -> bool { far(2 * ceiling(), self.lower, v) || far(2 * ceiling(), self.upper, v) }
    }
    impl Range {
        pub open spec fn within(self, limits: Interval) -> Self { if self.le(Self::Bounds(limits)) { self } else { Self::Bounds(limits) } }
        pub open spec fn masks(self, d: Interval) -> bool { self matches Self::Bounds(i) && 0 <= i.lower && i.le(d) }
        pub open spec fn negative(self) -> bool { self is Unknown || (self matches Self::Bounds(i) && i.lower < 0) }
        pub open spec fn reaches(self, side: Side, v: int, strict: bool) -> bool {
            self is Unknown || (self matches Self::Bounds(i) && if side is Below { i.upper == ceiling() || v + strict as int <= i.upper } else { i.lower == floor() || i.lower <= v - strict as int })
        }
        pub open spec fn values(self) -> Cases<int> {
            match self { Self::Bottom => |v: int| false, Self::Bounds(i) => i.values(), Self::Unknown => |v: int| true }
        }
    }
    impl Operator {
        pub open spec fn is_bitwise(self) -> bool { self is And || self is Or || self is Xor }
        pub open spec fn shifts(self) -> bool { self is Shl || self is Shr }
        pub open spec fn reads_high_bits(self) -> bool { self is Div || self is Rem || self is Shr }
        pub open spec fn keeps_low_bits(self, operand: Operand) -> bool { !self.reads_high_bits() && !(self is Shl && operand is Right) }
        pub open spec fn accepts_second(self, y: int) -> bool { (self is Div || self is Rem ==> 1 <= y) && (self.shifts() ==> 0 <= y) }
        pub open spec fn within(self, x: int, y: int) -> bool {
            self.accepts_second(y) && match self {
                Self::Add => modeled(x) || modeled(y) || (x < 0) == (y < 0),
                Self::Sub => modeled(x) || modeled(y) || (x < 0) != (y < 0),
                Self::Mul => (x == 0 ==> modeled(y)) && (y == 0 ==> modeled(x)),
                Self::Div | Self::Rem | Self::Shl | Self::Shr => modeled(x),
                _ => true,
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
        pub open spec fn applies(self, x: int, y: int) -> bool { (self.is_bitwise() ==> modeled(x) && modeled(y)) && self.within(x, y) }
        pub open spec fn maps(self, a: Cases<int>, b: Cases<int>, out: Cases<int>) -> bool {
            forall |x: int, y: int| a(x) && b(y) && self.applies(x, y) ==> out(#[trigger] self.exact(x, y))
        }
        pub open spec fn accepts(self, a: Cases<int>, b: Cases<int>) -> bool { forall |x: int, y: int| a(x) && b(y) ==> #[trigger] self.within(x, y) }
        /// The results at the ends of finite operands lie in `d`, or those of all bits that operands in `d` have.
        pub open spec fn stays(self, a: Range, b: Range, d: Interval) -> bool {
            if self.is_bitwise() { all_ones(d.upper) && (d.lower == 0 || d.lower == -1 - d.upper) && (a.le(Range::Bounds(d)) && b.le(Range::Bounds(d)) || self is And && (a.masks(d) || b.masks(d))) } else {
                a matches Range::Bounds(a) && b matches Range::Bounds(b) && a.is_finite() && b.is_finite() && d.is_finite()
                    && self.gives(a.lower as int, b.lower as int, d) && self.gives(a.lower as int, b.upper as int, d) && self.gives(a.upper as int, b.lower as int, d) && self.gives(a.upper as int, b.upper as int, d)
            }
        }
        /// The remainder with the largest magnitude.
        pub open spec fn furthest(x: int, y: int) -> int { max(1 - y, min(x, y - 1)) }
        pub open spec fn gives(self, x: int, y: int, i: Interval) -> bool {
            self.within(x, y) && if self is Rem { i.values()(0) && i.values()(Self::furthest(x, y)) } else { i.values()(self.exact(x, y)) }
        }
        pub open spec fn meets(self, margin: int, x: i128, y: i128, out: Option<Interval>) -> bool {
            forall |u: int, v: int| #![trigger far(margin, x, u), far(margin, y, v)] #![trigger self.exact(u, v)] far(margin, x, u) && far(margin, y, v) ==> (out matches Some(i) ==> self.gives(u, v, i))
        }
        pub open spec fn gives_corners(self, a: Interval, b: Interval, i: Interval) -> bool { forall |x: int, y: int| a.ends_at(x) && b.ends_at(y) ==> #[trigger] self.gives(x, y, i) }
        /// Any available bound on a translation survives. A non-increasing operation needs no slack.
        pub open spec fn keeps_bound(self, lhs: Range, rhs: Range, out: Option<i128>) -> bool {
            &&& (lhs is Bottom || rhs is Bottom) ==> out == Some(0i128)
            &&& !lhs.negative() && (self is And || self.reads_high_bits() && !rhs.reaches(Side::Above, 0, self is Shr)) ==> (out matches Some(x) && x <= 0)
            &&& forall |d: Interval| !(lhs is Bottom || rhs is Bottom) && #[trigger] rhs.le(Range::Bounds(d)) ==> {
                &&& self is Add && d.upper < ceiling() ==> (out matches Some(x) && x <= d.upper)
                &&& self is Sub && d.lower > floor() ==> (out matches Some(x) && x <= -d.lower)
            }
        }
        pub open spec fn makes_negative_zero(self, a: Range, b: Range) -> bool { self is Mul && (a.negative() && b.values()(0) || b.negative() && a.values()(0)) || self is Rem && a.negative() && !(b is Bottom) }
        pub open spec fn negative_zero(self, x: int, y: int) -> bool { self is Mul && x * y == 0 && (x < 0 || y < 0) || self is Rem && x < 0 }
        pub open spec fn returned_by(self, r: Integer, precision: Precision, observed: ObservedBits, x: int, y: int) -> bool {
            let (result, exact) = (self.exact(x, y), doubles().values());
            &&& self.within(x, y) && (self.shifts() ==> y < r.bits())
            &&& precision is Double ==> (if self is Div || self is Rem { exact(x) && exact(y) } else { exact(result) }) && !(observed is All && self.negative_zero(x, y))
            &&& r.wrapped(self.exact(precision.converted(r, x), precision.converted(r, y))) == r.wrapped(result)
            &&& observed is All ==> r.wrapped(result) == result
        }
        pub open spec fn reads_alike(self, operand: Operand, observed: Option<Integer>, read: Option<Integer>, x: int, u: int, y: int) -> bool {
            let ((a, b), (c, d)) = if operand is Left { ((x, y), (u, y)) } else { ((y, x), (y, u)) };
            self.applies(a, b) && self.applies(c, d) && agree(read, x, u) ==> agree(observed, self.exact(a, b), self.exact(c, d))
        }
        pub open spec fn on_words(self, word: Integer, x: int, y: int) -> int {
            word.wrapped(self.exact(word.wrapped(x), if self.shifts() { y % 32 } else { word.wrapped(y) }))
        }
    }
}
mod laws {
    use super::*;
    use vstd::{arithmetic::{div_mod::*, power2::*}, bits::*, std_specs::bits::*};
    pub(super) broadcast proof fn products(x: int, y: int) by (nonlinear_arith)
        ensures if x == 0 || y == 0 { #[trigger] (x * y) == 0 } else if (x < 0) == (y < 0) { abs(x) <= x * y && abs(y) <= x * y } else { x * y <= -abs(x) && x * y <= -abs(y) },
    {}
    pub(super) broadcast proof fn quotients(x: int, d: int) by (nonlinear_arith)
        requires 1 <= d,
        ensures between(x, #[trigger] (x / d), if x < 0 { -1int } else { 0 }), abs(x) < d ==> x / d == if x < 0 { -1int } else { 0 },
    {}
    proof fn quotient(a: int, x: int, d: int, e: int) by (nonlinear_arith) requires 1 <= d <= e, a <= x, ensures a / d <= x / d, x < 0 ==> x / d <= x / e <= -1, 0 <= x ==> 0 <= x / e <= x / d {}
    pub(super) broadcast proof fn powers(y: nat) ensures 1 <= #[trigger] pow2(y), if y < 127 { pow2(y) < ceiling() } else { ceiling() < pow2(y) } {
        broadcast use lemma_pow2_strictly_increases;
        lemma2_to64_rest(); lemma_pow2_adds(63, 64); lemma_pow2_unfold(127); lemma_pow2_pos(y);
    }
    proof fn monotone(op: Operator, a: int, x: int, b: int, c: int, y: int, d: int)
        requires a <= x <= b, c <= y <= d, op.accepts_second(c), !op.is_bitwise(), !(op is Rem),
        ensures between(op.exact(a, y), op.exact(x, y), op.exact(b, y)), between(op.exact(x, c), op.exact(x, y), op.exact(x, d)),
    {
        broadcast use lemma_pow2_strictly_increases;
        let (p, q, r) = if op.shifts() { (pow2(c as nat) as int, pow2(y as nat) as int, pow2(d as nat) as int) } else { (c, y, d) };
        assert(between(a * q, x * q, b * q) && between(x * p, x * q, x * r)) by (nonlinear_arith) requires a <= x <= b, p <= q <= r;
        powers(c as nat);
        if op is Div || op is Shr { quotient(a, x, q, r); quotient(x, b, q, r); quotient(x, x, p, q); quotient(-x, -a, q, r); quotient(-b, -x, q, r); quotient(-x, -x, p, q); }
    }
    pub(super) broadcast proof fn reduced(op: Operator, x: int, y: int)
        ensures #![trigger op.exact(x, y)] op is Sub ==> op.exact(x, y) == Operator::Add.exact(x, -y), op is Shl ==> op.exact(x, y) == Operator::Mul.exact(x, pow2(y as nat) as int),
    {}
    pub(super) broadcast proof fn parts(op: Operator, x: int, y: int)
        requires op.reads_high_bits() && op.accepts_second(y) || op is And && modeled(x) && modeled(y) && 0 <= x,
        ensures between(x, #[trigger] op.exact(x, y), if op is Shr && x < 0 { -1int } else { 0 }),
    { if op is Shr { powers(y as nat); quotients(x, pow2(y as nat) as int); } else if op is And { ends_are_filled(Integer::U8); bits(op, x, y, i128::MAX); } else { lemma_mod_decreases(abs(x), y as nat); } }
    pub(super) broadcast proof fn boxes(op: Operator, a: Interval, b: Interval, i: Interval)
        requires #[trigger] op.gives_corners(a, b, i), a.opens(), b.opens(), !op.is_bitwise(),
        ensures op.maps(a.values(), b.values(), i.values()), i != Interval::FULL ==> op.accepts(a.values(), b.values()),
    {
        assert forall |x: int, y: int| a.values()(x) && b.values()(y) implies (#[trigger] op.within(x, y) ==> i.values()(op.exact(x, y))) && (i != Interval::FULL ==> op.within(x, y)) by {
            let reach = |end: i128, v: int| if end == floor() { -2 * ceiling() - 1 - abs(v) } else if end == ceiling() { 2 * ceiling() + 1 + abs(v) } else { end as int };
            let (p, q, r, s) = (reach(a.lower, x), reach(a.upper, x), reach(b.lower, y), reach(b.upper, y));
            assert(op.gives(p, r, i) && op.gives(p, s, i) && op.gives(q, r, i) && op.gives(q, s, i));
            products(p, r); products(p, s); products(q, r); products(q, s);
            if op is Rem { parts(op, x, y); assert(between(0, op.exact(x, y), p) || between(0, op.exact(x, y), q)); } else { monotone(op, p, x, q, r, y, s); monotone(op, p, p, q, r, y, s); monotone(op, p, q, q, r, y, s); }
        }
    }
    pub(super) broadcast proof fn fills(v: u128)
        requires v <= i128::MAX,
        ensures ({ let m = i128::MAX >> (u128_leading_zeros(v) - 1) as u32; 1 <= #[trigger] u128_leading_zeros(v) && v <= m && all_ones(m) && forall |k: i128| v <= k && #[trigger] all_ones(k) ==> m <= k }),
    {
        let (z, top) = (u128_leading_zeros(v), i128::MAX);
        let m = top >> sub(z, 1);
        assert(1 <= z && v <= m && m as u128 & add(m as u128, 1) == 0 && forall |k: i128| 0 <= k && v <= k as u128 && #[trigger] (k as u128 & add(k as u128, 1)) == 0 ==> m <= k) by (bit_vector)
            requires top == 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff, m == top >> sub(z, 1), v <= top, z <= 128, z < 128 ==> (v >> sub(127, z as u128)) & 1 != 0, v >> sub(128, z as u128) == 0;
    }
    #[verifier::inline]
    pub open spec fn bits_stay(x: i128, y: i128, m: i128) -> bool {
        &&& !m <= x & y && x & y <= m && !m <= x | y && x | y <= m && !m <= x ^ y && x ^ y <= m
        &&& (x >= 0 ==> 0 <= x & y && x & y <= x) && (y >= 0 ==> 0 <= x & y && x & y <= y) && (x >= 0 && y >= 0 ==> 0 <= x | y && 0 <= x ^ y)
        &&& !m == -1 - m
    }
    pub(super) broadcast proof fn bits(op: Operator, x: int, y: int, m: i128)
        requires #[trigger] op.applies(x, y), #[trigger] all_ones(m), -1 - m <= x <= m, -1 - m <= y <= m,
        ensures bits_stay(x as i128, y as i128, m),
    {
        let (x, y) = (x as i128, y as i128);
        assert(bits_stay(x, y, m)) by (bit_vector) requires m >= 0, m as u128 & add(m as u128, 1) == 0, -1 - m <= x <= m, -1 - m <= y <= m;
    }
    pub(super) broadcast proof fn registers_hold(op: Operator, r: Integer, x: int, y: int)
        requires op.reads_high_bits(), op.applies(x, y), r.limits().values()(x), r.limits().values()(y),
        ensures #[trigger] r.wrapped(op.exact(x, y)) == op.exact(x, y),
    { r.wraps(op.exact(x, y)); parts(op, x, y); }
    proof fn ends_are_filled(r: Integer) ensures all_ones(i128::MAX), all_ones(r.limits().upper) {
        assert(forall |m: u128| m == 0x7f || m == 0xff || m == 0x7fff || m == 0xffff || m == 0x7fff_ffff || m == 0xffff_ffff || m == 0x7fff_ffff_ffff_ffff || m == 0xffff_ffff_ffff_ffff || m == 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff ==> #[trigger] (m & add(m, 1)) == 0) by (bit_vector);
    }
    pub(super) broadcast proof fn congruent(op: Operator, r: Integer, x: int, y: int, u: int, v: int)
        requires !op.reads_high_bits(), op is Shl ==> y == v, op.is_bitwise() ==> modeled(x) && modeled(y) && modeled(u) && modeled(v), r.wrapped(x) == r.wrapped(u), r.wrapped(y) == r.wrapped(v),
        ensures #[trigger] r.wrapped(op.exact(x, y)) == #[trigger] r.wrapped(op.exact(u, v)),
    {
        broadcast use low_bits;
        let (m, p, q) = if op is Shl { (r.patterns(), pow2(y as nat) as int, pow2(v as nat) as int) } else { (r.patterns(), y, v) };
        lemma_add_mod_noop(x, y, m); lemma_sub_mod_noop(x, y, m); lemma_mul_mod_noop(x, p, m); lemma_add_mod_noop(u, v, m); lemma_sub_mod_noop(u, v, m); lemma_mul_mod_noop(u, q, m);
        r.same_bits(x, u); r.same_bits(y, v); r.same_bits(op.exact(x, y), op.exact(u, v));
        if op.is_bitwise() {
            let (x, y, u, v, k) = (x as i128, y as i128, u as i128, v as i128, low_bits_mask(r.bits() as nat) as u128);
            assert((x & y) as u128 & k == (u & v) as u128 & k && (x | y) as u128 & k == (u | v) as u128 & k && (x ^ y) as u128 & k == (u ^ v) as u128 & k) by (bit_vector)
                requires x as u128 & k == u as u128 & k, y as u128 & k == v as u128 & k;
        }
    }
    broadcast proof fn low_bits(r: Integer, v: i128) ensures #[trigger] (v as u128 & low_bits_mask(r.bits() as nat) as u128) == v as int % r.patterns() {
        lemma2_to64(); lemma_pow2_adds(64, 64); lemma_pow2_adds(r.bits() as nat, (128 - r.bits()) as nat);
        assert(v < 0 ==> v as u128 == v + 0x1_0000_0000_0000_0000_0000_0000_0000_0000) by (bit_vector);
        lemma_mod_multiples_vanish(pow2((128 - r.bits()) as nat) as int, v as int, r.patterns());
        lemma_u128_low_bits_mask_is_mod(v as u128, r.bits() as nat);
    }
    pub(super) broadcast proof fn masks_hide(operand: Operand, observed: Option<Integer>, r: Integer, x: int, u: int, y: int)
        requires 0 <= y, r.limits().values()(y),
        ensures #[trigger] Operator::And.reads_alike(operand, observed, Some(r), x, u, y),
    {
        let op = Operator::And;
        if modeled(x) && modeled(u) && modeled(y) && r.wrapped(x) == r.wrapped(u) {
            assert(forall |a: i128, b: i128| #[trigger] (a & b) == b & a) by (bit_vector);
            congruent(op, r, x, y, u, y); parts(op, y, x); parts(op, y, u); r.wraps(op.exact(x, y)); r.wraps(op.exact(u, y));
        }
    }
}
}
