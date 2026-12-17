use crate::laws::Order;
verus! {
impl Order<()> for Delivery {
    open(crate) spec fn le(self,c:(),b:Self)->bool { self.level(c)<=b.level(c) }
    open(crate) spec fn level(self,_:())->nat {match self {Self::Never=>0,Self::Queued=>1,Self::Immediate=>2}}
    proof fn ordered(self,c:(),b:Self,d:Self) {}
}
}
