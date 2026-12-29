verus! {
use crate::law::Order;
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

pub(super) closed spec fn covers(args:[Range;2],span:Range)->bool {
    span is Bounds ==> forall |x:int,y:int| #[trigger] admits(args[0],x) && #[trigger] admits(args[1],y)
        ==> admits(span,x*y)
}
pub(super) closed spec fn exact_for_all(args:[Range;2],d:Demand,i:Integer)->bool {
    forall |x:int,y:int| #[trigger] admits(args[0],x) && #[trigger] admits(args[1],y) ==> {
        &&& -9007199254740992<=x*y<=9007199254740992
        &&& d is Observed ==> i.range().lower<=x*y<=i.range().upper && !(x<0 && y==0 || y<0 && x==0)
    }
}
proof fn extrema(a:Interval,b:Interval,span:Interval)
    requires
        span.lower<=a.lower*b.lower<=span.upper,span.lower<=a.lower*b.upper<=span.upper,
        span.lower<=a.upper*b.lower<=span.upper,span.lower<=a.upper*b.upper<=span.upper
    ensures covers([Range::Bounds(a),Range::Bounds(b)],Range::Bounds(span))
{
    assert forall |x:int,y:int| #[trigger] admits(Range::Bounds(a),x) && #[trigger] admits(Range::Bounds(b),y)
        implies span.lower<=x*y<=span.upper by {
        assert(span.lower<=x*y<=span.upper) by(nonlinear_arith)
            requires a.lower<=x<=a.upper,b.lower<=y<=b.upper,
                span.lower<=a.lower*b.lower<=span.upper,span.lower<=a.lower*b.upper<=span.upper,
                span.lower<=a.upper*b.lower<=span.upper,span.lower<=a.upper*b.upper<=span.upper;
    }
}
}
