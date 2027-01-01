use crate::law::{Order, least};
use vstd::arithmetic::div_mod::*;
verus! {
broadcast use laws::shifted;
mod laws {
    use super::*;
    pub broadcast proof fn shifted(bits: u64, shift: u32) by (bit_vector)
        requires shift == 0 || shift == 32 || shift == 48 || shift == 56,
        ensures
            ((#[trigger] (bits << shift)) >> shift) << shift == bits << shift && (((bits << shift) as i64 >> shift) as u64) << shift == bits << shift,
            ((bits << shift) as i64 >> shift) as u64 as i64 == (bits << shift) as i64 >> shift,
            shift == 32 ==> (bits << shift) >> shift <= 0xffff_ffff && -0x8000_0000 <= (bits << shift) as i64 >> shift <= 0x7fff_ffff,
            shift == 48 ==> (bits << shift) >> shift <= 0xffff && -0x8000 <= (bits << shift) as i64 >> shift <= 0x7fff,
            shift == 56 ==> (bits << shift) >> shift <= 0xff && -0x80 <= (bits << shift) as i64 >> shift <= 0x7f,
    {}
}
pub open spec fn doubles() -> Interval { Interval { lower: -0x20_0000_0000_0000i128, upper: 0x20_0000_0000_0000 } }
impl IntegerToken {
    pub open spec fn decoded(self, signed: bool, out: Option<u64>) -> bool {
        match self {
            Self::Exact { negative, magnitude } => {
                let v = if negative { -(magnitude as int) } else { magnitude as int };
                let limits = (if signed { Integer::I64 } else { Integer::U64 }).limits();
                &&& out is Some <==> limits.lower <= v <= limits.upper
                &&& out matches Some(bits) ==> bits == if v < 0 { v + 0x1_0000_0000_0000_0000 } else { v }
            }
            _ => out is None,
        }
    }
}
impl Integer {
    pub open spec fn patterns(self) -> int { self.limits().upper - self.limits().lower + 1 }
    #[verifier::opaque]
    pub open spec fn wrapped(self, v: int) -> int { (v - self.limits().lower) % self.patterns() + self.limits().lower }
    pub broadcast proof fn wraps(self, v: int)
        ensures self.limits().lower <= #[trigger] self.wrapped(v) <= self.limits().upper, self.limits().lower <= v <= self.limits().upper <==> self.wrapped(v) == v,
    {
        reveal(Integer::wrapped);
        if self.limits().lower <= v <= self.limits().upper { lemma_small_mod((v - self.limits().lower) as nat, self.patterns() as nat); }
    }
    pub proof fn same_bits(self, v: int, w: int) ensures self.wrapped(v) == self.wrapped(w) <==> v % self.patterns() == w % self.patterns() {
        reveal(Integer::wrapped);
        let (low, m) = (self.limits().lower as int, self.patterns());
        lemma_mod_equivalence(v, w, m); lemma_mod_equivalence(v - low, w - low, m);
    }
}
pub open spec fn is_end(end: i128) -> bool { end == i128::MIN || end == i128::MAX || exists |c: Integer| end == (#[trigger] c.limits()).lower || end == c.limits().upper }
impl Interval {
    pub open spec fn narrowest(self, out: Option<Integer>) -> bool {
        &&& out matches Some(x) ==> self.le(x.limits()) && (self.lower < 0) == (x.limits().lower < 0)
        &&& forall |y: Integer| self.le(#[trigger] y.limits()) ==> (out matches Some(x) && x.bits() <= y.bits())
    }
}
pub open spec fn common(a: Integer, b: Integer, out: Option<Integer>) -> bool {
    forall |y: Integer| (out matches Some(x) && x.limits().le(#[trigger] y.limits())) == (a.limits().le(y.limits()) && b.limits().le(y.limits()))
}
impl Order for Interval {
    open spec fn le(self, b: Self) -> bool { b.lower <= self.lower && self.upper <= b.upper }
    proof fn ordered(self, b: Self, c: Self) {}
}
impl Order for Integer {
    open spec fn le(self, b: Self) -> bool { b is U64 || self.limits().le(b.limits()) }
    proof fn ordered(self, b: Self, c: Self) {}
}
}
