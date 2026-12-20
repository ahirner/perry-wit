use vstd::prelude::*;
use crate::order::Order;

checked!(abi {
    verus! { broadcast use { super::width, super::pair }; }
}, "../runtime/abi/src/layout/numeric.rs");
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
    pub open spec fn negative(self) -> bool {
        matches!(self, Self::Signed | Self::S8 | Self::S16 | Self::S32 | Self::S64)
    }
}
impl Integer {
    pub open spec fn domain(self) -> (u32, nat, i128, i128) {
        match self {
            Self::U8 => (8, 1, 0, u8::MAX as i128),
            Self::I8 => (8, 1, i8::MIN as i128, i8::MAX as i128),
            Self::U16 => (16, 2, 0, u16::MAX as i128),
            Self::I16 => (16, 2, i16::MIN as i128, i16::MAX as i128),
            Self::U32 => (32, 3, 0, u32::MAX as i128),
            Self::I32 => (32, 3, i32::MIN as i128, i32::MAX as i128),
            Self::U64 => (64, 4, 0, u64::MAX as i128),
            Self::I64 => (64, 4, i64::MIN as i128, i64::MAX as i128),
        }
    }
    pub open spec fn range(self) -> Interval {
        Interval { lower: self.domain().2, upper: self.domain().3 }
    }
    pub open spec fn height(self) -> nat { self.domain().1 }
}

#[verifier::bit_vector]
pub broadcast proof fn width(rank: u8)
    requires rank < 4,
    ensures #[trigger] (8u32 << rank) == if rank <= 1 {
        if rank == 0 { 8u32 } else { 16u32 }
    } else if rank == 2 { 32u32 } else { 64u32 },
{}

impl Integer {
    pub open spec fn common(self, b: Self, out: Option<Self>) -> bool {
        &&& out.is_some() ==> self.range().inside(out.unwrap().range()) && b.range().inside(out.unwrap().range())
        &&& forall |x: Self| #[trigger] self.range().inside(x.range()) && b.range().inside(x.range())
            ==> out.is_some() && out.unwrap().range().inside(x.range())
    }
}
pub open spec fn endpoints() -> Set<i128> {
    set![i128::MIN, Integer::I64.range().lower, Integer::I32.range().lower,
        Integer::I16.range().lower, Integer::I8.range().lower, Integer::U8.range().lower,
        Integer::I8.range().upper, Integer::U8.range().upper, Integer::I16.range().upper,
        Integer::U16.range().upper, Integer::I32.range().upper, Integer::U32.range().upper,
        Integer::I64.range().upper, Integer::U64.range().upper, i128::MAX]
}
impl Interval {
    pub open spec fn inhabited(self) -> bool { self.contains(self.lower) && self.contains(self.upper) }
    pub open spec fn contains(self, x: i128) -> bool { self.lower <= x <= self.upper }
    pub open spec fn inside(self, x: Self) -> bool { x.lower <= self.lower && self.upper <= x.upper }
    pub open spec fn span(self, r: Self) -> Self {
        Self { lower: if self.lower < r.lower { self.lower } else { r.lower },
            upper: if self.upper > r.upper { self.upper } else { r.upper } }
    }
    pub open spec fn preserves(self, result: Self) -> bool {
        &&& self.inside(result)
        &&& forall |i: Integer| #[trigger] self.inside(i.range()) ==> result.inside(i.range())
    }
    pub open spec fn maximal(self, result: Self) -> bool {
        &&& endpoints().contains(result.lower) && result.lower <= 0
        &&& endpoints().contains(result.upper) && result.upper > 0
        &&& self.preserves(result) && forall |x: Self| #[trigger] self.preserves(x) ==> x.inside(result)
    }
    pub open spec fn best(self, out: Option<Integer>) -> bool {
        &&& out.is_some() ==>
            self.inside(out.unwrap().range()) && (self.lower < 0) == (out.unwrap().range().lower < 0)
        &&& forall |x: Integer| self.inside(#[trigger] x.range()) ==>
            out.is_some() && out.unwrap().height() <= x.height()
    }
}
pub broadcast proof fn pair(a: Integer, b: Integer, out: Option<Integer>)
    requires #[trigger] a.range().span(b.range()).best(out),
    ensures a.common(b, out),
{
    let span = a.range().span(b.range());
    assert forall |x: Integer| #[trigger] a.range().inside(x.range()) && b.range().inside(x.range())
        implies out.is_some() && out.unwrap().range().inside(x.range()) by {
        assert(span.inside(x.range()));
        if span.lower >= 0 {
            let widest = if a.height() >= b.height() { a } else { b };
            assert(span.inside(widest.range()));
        }
    }
}
impl Order for Integer {
    open spec fn le(self, b: Self) -> bool { b == Self::U64 || self.range().inside(b.range()) }
    open spec fn level(self) -> nat { self.height() + (self == Self::U64) as nat }
    proof fn ordered(self, b: Self, d: Self) {}
}
}
