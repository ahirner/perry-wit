use vstd::prelude::*;
use crate::order::{Order, least};

checked!(abi, "../runtime/abi/src/layout/numeric.rs");
pub(crate) use abi::{Integer, Interval, UNDEFINED, NULL, OMITTED};
use abi::Tag;

verus! {
impl vstd::std_specs::convert::TryFromSpecImpl<i32> for Tag {
    open spec fn obeys_try_from_spec() -> bool { true }
    open spec fn try_from_spec(n: i32) -> Result<Self, i32> {
        use Tag::*;
        let tags = seq![Float, Signed, Unsigned, Undefined, Null, Omitted, U8, S8, U16, S16, U32, S32, U64, S64];
        if 0 <= n < tags.len() { Ok(tags[n as int]) } else { Err(n) }
    }
}
impl Tag {
    pub open spec fn negative(self) -> bool { matches!(self, Self::Signed | Self::S8 | Self::S16 | Self::S32 | Self::S64) }
}
pub open spec fn fits_allocation(bytes: int) -> bool {
    (bytes + 8 + 1023) / 1024 * 1024 <= i32::MAX
}
impl Integer {
    pub open spec fn domain(self) -> (u32, nat, i128, i128) {
        match self {
            Self::U8 => (8, 1, 0, u8::MAX as i128), Self::I8 => (8, 1, i8::MIN as i128, i8::MAX as i128),
            Self::U16 => (16, 2, 0, u16::MAX as i128), Self::I16 => (16, 2, i16::MIN as i128, i16::MAX as i128),
            Self::U32 => (32, 3, 0, u32::MAX as i128), Self::I32 => (32, 3, i32::MIN as i128, i32::MAX as i128),
            Self::U64 => (64, 4, 0, u64::MAX as i128), Self::I64 => (64, 4, i64::MIN as i128, i64::MAX as i128),
        }
    }
    pub open spec fn range(self) -> Interval { Interval { lower: self.domain().2, upper: self.domain().3 } }
    pub open spec fn height(self) -> nat { self.domain().1 }
}

pub open spec fn endpoints() -> Set<i128> {
    set![i128::MIN, Integer::I64.range().lower, Integer::I32.range().lower,
        Integer::I16.range().lower, Integer::I8.range().lower, Integer::U8.range().lower,
        Integer::I8.range().upper, Integer::U8.range().upper, Integer::I16.range().upper,
        Integer::U16.range().upper, Integer::I32.range().upper, Integer::U32.range().upper,
        Integer::I64.range().upper, Integer::U64.range().upper, i128::MAX]
}
partial_order!(Interval, open self <= x { x.lower <= self.lower && self.upper <= x.upper });
impl Interval {
    pub open spec fn common(self, other: Self, out: Option<Integer>) -> bool {
        exists |h: Interval| #[trigger] least(self, other, h)
            && h.best(out)
    }
    pub open spec fn decides(self, rhs: Self, less: bool, equal: bool, greater: bool, out: Option<bool>) -> bool {
        let agrees = |b: bool| forall |x: i128, y: i128| #![trigger self.contains(x), rhs.contains(y)]
            #![trigger self.contains(x), self.contains(y)] #![trigger rhs.contains(x), rhs.contains(y)]
            self.contains(x) && rhs.contains(y) ==> b == (if x < y { less } else if x == y { equal } else { greater });
        self.inhabited() && rhs.inhabited() ==> (out == Some(true) <==> agrees(true)) && (out == Some(false) <==> agrees(false))
    }
    pub open spec fn inhabited(self) -> bool { self.contains(self.lower) && self.contains(self.upper) }
    pub open spec fn contains(self, x: i128) -> bool { self.lower <= x <= self.upper }
    pub open spec fn preserves(self, result: Self) -> bool {
        self.le(result) && forall |i: Integer| #[trigger] self.le(i.range()) == result.le(i.range())
    }
    pub open spec fn maximal(self, result: Self) -> bool {
        &&& endpoints().contains(result.lower) && result.lower <= 0 && endpoints().contains(result.upper) && result.upper > 0
        &&& self.preserves(result) && forall |x: Self| #[trigger] self.preserves(x) ==> x.le(result)
    }
    pub open spec fn best(self, out: Option<Integer>) -> bool {
        &&& out.is_some() ==> self.le(out.unwrap().range()) && (self.lower < 0) == (out.unwrap().range().lower < 0)
        &&& forall |x: Integer| self.le(#[trigger] x.range()) ==> out.is_some() && out.unwrap().height() <= x.height()
    }
}
partial_order!(Integer, open self <= b { b == Self::U64 || self.range().le(b.range()) });
}
