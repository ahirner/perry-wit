use crate::law::{Order, least};
use vstd::arithmetic::div_mod::*;
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive };
impl Integer {
    pub open spec fn height(self) -> nat {
        match self { Self::U8 | Self::I8 => 1, Self::U16 | Self::I16 => 2, Self::U32 | Self::I32 => 3, Self::U64 | Self::I64 => 4 }
    }
    pub open spec fn range(self) -> Interval {
        let (lower, upper): (int, int) = match self {
            Self::U8 => (0, 0xff), Self::I8 => (-0x80, 0x7f), Self::U16 => (0, 0xffff), Self::I16 => (-0x8000, 0x7fff),
            Self::U32 => (0, 0xffff_ffff), Self::I32 => (-0x8000_0000, 0x7fff_ffff),
            Self::U64 => (0, 0xffff_ffff_ffff_ffff), Self::I64 => (-0x8000_0000_0000_0000, 0x7fff_ffff_ffff_ffff),
        };
        Interval { lower: lower as i128, upper: upper as i128 }
    }
    pub open spec fn width(self) -> nat {
        match self { Self::U8 | Self::I8 => 8, Self::U16 | Self::I16 => 16, Self::U32 | Self::I32 => 32, Self::U64 | Self::I64 => 64 }
    }
    pub open spec fn patterns(self) -> int { self.range().upper - self.range().lower + 1 }
    pub open spec fn wrapped(self, v: int) -> int { (v - self.range().lower) % self.patterns() + self.range().lower }
    pub proof fn wrapping_keeps_values_in_range(self, v: int)
        ensures self.range().lower <= self.wrapped(v) <= self.range().upper, self.range().lower <= v <= self.range().upper <==> self.wrapped(v) == v,
    {
        lemma_mod_bound(v - self.range().lower, self.patterns());
        if self.range().lower <= v <= self.range().upper { lemma_small_mod((v - self.range().lower) as nat, self.patterns() as nat); }
    }
    pub proof fn wrapping_keeps_residues(self, v: int) ensures self.wrapped(v) % self.patterns() == v % self.patterns() {
        lemma_add_mod_noop_right(self.range().lower as int, v - self.range().lower, self.patterns());
    }
    pub proof fn equal_residues_wrap_alike(self, v: int, w: int)
        requires v % self.patterns() == w % self.patterns(),
        ensures self.wrapped(v) == self.wrapped(w),
    {
        lemma_sub_mod_noop(v, self.range().lower as int, self.patterns());
        lemma_sub_mod_noop(w, self.range().lower as int, self.patterns());
    }
}
impl Integer {
    pub open spec fn lower_end(end: i128) -> bool { end == i128::MIN || exists |c: Self| end == (#[trigger] c.range()).lower }
    pub open spec fn upper_end(end: i128) -> bool { end == i128::MAX || exists |c: Self| end == (#[trigger] c.range()).upper }
}
impl Interval {
    pub open spec fn straddles(self) -> nat { if self.lower < 0 <= self.upper { 1 } else { 0 } }
    pub open spec fn negatives(self) -> Self { Self { upper: -1i128, ..self } }
    pub open spec fn nonnegatives(self) -> Self { Self { lower: 0i128, ..self } }
    pub open spec fn complemented(self) -> Self { Self { lower: (-1 - self.upper) as i128, upper: (-1 - self.lower) as i128 } }
    pub open spec fn enveloped(self, out: Self) -> bool {
        &&& self.le(out) && Integer::lower_end(out.lower) && Integer::upper_end(out.upper)
        &&& forall |w: Self| #[trigger] w.le(out) <==> forall |c: Integer| self.le(#[trigger] c.range()) ==> w.le(c.range())
    }
    pub open spec fn narrowest(self, out: Option<Integer>) -> bool {
        match out {
            Some(x) => self.le(x.range()) && (self.lower < 0) == (x.range().lower < 0)
                && forall |y: Integer| self.le(#[trigger] y.range()) ==> x.height() <= y.height(),
            None => forall |y: Integer| !self.le(#[trigger] y.range()),
        }
    }
}
pub open spec fn common(a: Integer, b: Integer, out: Option<Integer>) -> bool {
    match out {
        Some(x) => forall |y: Integer| x.range().le(#[trigger] y.range()) <==> a.range().le(y.range()) && b.range().le(y.range()),
        None => forall |y: Integer| !(a.range().le(#[trigger] y.range()) && b.range().le(y.range())),
    }
}
impl Order for Interval {
    open spec fn le(self, b: Self) -> bool { b.lower <= self.lower && self.upper <= b.upper }
    proof fn ordered(self, b: Self, c: Self) {}
}
impl Order for Integer {
    open spec fn le(self, b: Self) -> bool { b is U64 || self.range().le(b.range()) }
    proof fn ordered(self, b: Self, c: Self) {}
}
}
