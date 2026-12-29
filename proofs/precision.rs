verus! {
use crate::{Interval,law::Order};
spec fn admits(r:Range,n:int)->bool {r matches Range::Bounds(b) && b.lower<=n<=b.upper}
pub(super) closed spec fn admissible(op:BinaryKind,d:Demand,args:[Range;2],span:Range,base:Integer,result:Option<Integer>)->bool {
    &&& result matches Some(i) ==> {
        &&& base.range().le(i.range())
        &&& d is Observed ==> (span matches Range::Bounds(b) && b.le(i.range()))
        &&& op is Mul ==> {
            &&& span matches Range::Bounds(b) && b.le(Interval::CONSECUTIVE_DOUBLES)
            &&& d is Observed ==> forall |x:int,y:int| #[trigger] admits(args[0],x) && #[trigger] admits(args[1],y)
                ==> !(x<0 && y==0 || y<0 && x==0)
        }
    }
    &&& d is Truncated && !(op is Mul) ==> result==Some(base)
}
}
