use crate::join::Order;
verus! {
impl Integer {
    pub open spec fn range(self) -> Interval {
        let (lo,hi): (int,int) = match self {
            Self::U8 => (0,0xff), Self::I8 => (-0x80,0x7f),
            Self::U16 => (0,0xffff), Self::I16 => (-0x8000,0x7fff),
            Self::U32 => (0,0xffff_ffff), Self::I32 => (-0x8000_0000,0x7fff_ffff),
            Self::U64 => (0,u64::MAX as int), Self::I64 => (i64::MIN as int,i64::MAX as int),
        };
        Interval {lower:lo as i128, upper:hi as i128}
    }
}
impl Order for Integer {
    open spec fn le(self,b:Self)->bool { b is U64 || self.range().le(b.range()) }
    proof fn order(self,b:Self,c:Self) {}
}
impl Order for Interval {
    open spec fn le(self,b:Self)->bool { b.lower <= self.lower && self.upper <= b.upper }
    proof fn order(self,b:Self,c:Self) {}
}
impl Interval {
    pub open spec fn fits(self,out:Option<Integer>)->bool {
        match out {
            Some(x)=>self.le(x.range()) && (self.lower < 0) == (x.range().lower < 0)
                && forall |y:Integer| self.le(#[trigger] y.range()) ==>
                    x.range().upper - x.range().lower <= y.range().upper - y.range().lower,
            None=>forall |y:Integer| !self.le(#[trigger] y.range()),
        }
    }
}
pub open spec fn common(a:Interval,b:Interval,out:Option<Integer>)->bool {
    forall |y:Integer| a.le(#[trigger] y.range()) && b.le(y.range()) <==>
        (out matches Some(x) && x.range().le(y.range()))
}
}
