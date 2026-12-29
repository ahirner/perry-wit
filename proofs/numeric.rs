use crate::law::{Order, least};
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive };
impl vstd::std_specs::convert::TryFromSpecImpl<i32> for Tag {
    open spec fn obeys_try_from_spec() -> bool { false }
    open spec fn try_from_spec(n: i32) -> Result<Self, i32> { arbitrary() }
}
impl Integer {
    pub open spec fn read(self,x:u64)->int {
        if self.range().lower<0 && x>i64::MAX { x-18446744073709551616 } else { x as int }
    }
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
}
impl Interval {
    pub(super) proof fn consecutive()
        ensures Self::CONSECUTIVE_DOUBLES.lower == -9007199254740992, Self::CONSECUTIVE_DOUBLES.upper == 9007199254740992
    {}
    pub open spec fn enveloped(self, out: Self) -> bool {
        forall |w: Self| #[trigger] w.le(out) <==> forall |c: Integer| self.le(#[trigger] c.range()) ==> w.le(c.range())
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
