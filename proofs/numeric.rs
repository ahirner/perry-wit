use vstd::prelude::*;
use crate::order::Order;

mod abi {
    use vstd::prelude::*;
    verus! { broadcast use { super::width, super::magnitude, super::pair }; }
    include!("../runtime/abi/src/layout/numeric.rs");
}
pub(crate) use abi::Integer;
use abi::{Interval, Tag};

verus! {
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
#[verifier::bit_vector]
pub broadcast proof fn magnitude(n: u32)
    ensures
        n == 7 ==> #[trigger] (1i128 << n) == 128, n == 8 ==> (1i128 << n) == 256,
        n == 15 ==> (1i128 << n) == 32768, n == 16 ==> (1i128 << n) == 65536,
        n == 31 ==> (1i128 << n) == 2147483648, n == 32 ==> (1i128 << n) == 4294967296,
        n == 63 ==> (1i128 << n) == 9223372036854775808,
        n == 64 ==> (1i128 << n) == 18446744073709551616,
{}

impl Integer {
    pub open spec fn common(self, b: Self, out: Option<Self>) -> bool {
        &&& out.is_some() ==> self.range().inside(out.unwrap().range()) && b.range().inside(out.unwrap().range())
        &&& forall |x: Self| #[trigger] self.range().inside(x.range()) && b.range().inside(x.range())
            ==> out.is_some() && out.unwrap().range().inside(x.range())
    }
}
impl Interval {
    pub open spec fn inside(self, x: Self) -> bool { x.lower <= self.lower && self.upper <= x.upper }
    pub open spec fn span(self, r: Self) -> Self {
        Self { lower: if self.lower < r.lower { self.lower } else { r.lower },
            upper: if self.upper > r.upper { self.upper } else { r.upper } }
    }
    pub open spec fn best(self, out: Option<Integer>) -> bool {
        &&& out.is_some() ==>
            self.inside(out.unwrap().range()) && (self.lower < 0) == (out.unwrap().range().lower < 0)
        &&& forall |x: Integer| #[trigger] self.inside(x.range()) ==>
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
