use crate::{native::Repr, Integer};
verus! {
pub(super) spec const MOD:int=18446744073709551616;
pub(super) trait Word: Sized {
    spec fn bigint(self)->int;
    spec fn bits(self)->u64;
}
pub(super) trait Outcome: Sized { spec fn sent(self)->Option<u64>; }

pub(super) closed spec fn limbs<W:Word>(x:W,p:(W,W,W))->bool {
    let n=x.bigint();
    let m=if n<0 {-n} else {n};
    &&& (p.1.bits()!=0)==(n<0)
    &&& (p.2.bits()!=0)==(m>=MOD)
    &&& m<MOD ==> p.0.bits()==m
}
spec fn read(x:u64,t:Integer)->int {
    if t is I64 && x>i64::MAX { x-MOD } else { x as int }
}
pub(super) closed spec fn exact<W:Word,O:Outcome>(x:W,source:Repr,bigint:bool,t:Integer,out:Option<O>)->bool {
    let value=match source {
        Repr::Integer(i) if i is I64 || i is U64=>Some(read(x.bits(),i)),
        Repr::Ref if bigint=>Some(x.bigint()),
        _=>None,
    };
    if value.is_some() && (t is I64 || t is U64) { let n=value.unwrap();
        let r=t.range();
        out matches Some(o) && match o.sent() {
            Some(v)=> r.lower<=n<=r.upper && read(v,t)==n,
            None=>n<r.lower || n>r.upper,
        }
    } else {out is None}
}
}
