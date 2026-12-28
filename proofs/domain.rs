use crate::law::{Order,least};
verus! {
impl Order for Class {
    open spec fn le(self,b:Self) -> bool {
        self==b || b is Open || (self !is Open && b is Dynamic) || (self is Int32 && b is Number)
    }
    proof fn ordered(self,b:Self,c:Self) {}
}
impl Order for Bound {
    open spec fn le(self,b:Self) -> bool {
        self.class.le(b.class) && (b.refinement.is_some() ==> self.refinement==b.refinement)
    }
    proof fn ordered(self,b:Self,c:Self) {}
}
}
verus! {
broadcast use {crate::law::dominated,crate::law::reflexive};
impl Order for Values {
    open spec fn le(self,b:Self) -> bool {
        self.present.le(b.present) && self.absent.le(b.absent) && (self.missing ==> b.missing)
    }
    proof fn ordered(self,b:Self,c:Self) {
        self.present.ordered(b.present,c.present);
        self.absent.ordered(b.absent,c.absent);
    }
}
impl Values {
    pub open spec fn reads(self,r:Self) -> bool {
        &&& r.present == self.present && !r.missing
        &&& Some(Absence::Null).le(r.absent) == Some(Absence::Null).le(self.absent)
        &&& Some(Absence::Undefined).le(r.absent) == (self.missing || Some(Absence::Undefined).le(self.absent))
    }
    pub open spec fn permits(self,requested:Self,b:Boundary,a:Access) -> bool {
        &&& (a is Pending) == (self == Self::EMPTY)
        &&& (a is Validate) == (self != Self::EMPTY && b is Wit)
        &&& (a is Direct) == (self != Self::EMPTY && b is Guest && self.le(requested))
        &&& a is Guard ==> !self.le(requested)
    }
}
}
verus! {
pub open spec fn exact_i32(bits:u64) -> bool {
    let e = (bits >> 52) & 0x7ffu64;
    bits==0 || bits==0xc1e0_0000_0000_0000u64 ||
        (1023<=e<1054 && (bits >> (1075-e)) << (1075-e) == bits)
}
}
verus! {
pub proof fn bounds()
    ensures Values::EMPTY == (Values { present:None, absent:None, missing:false }),
        Values::UNKNOWN == (Values {present:Some(Bound {class:Class::Open,refinement:None}), absent:Some(Absence::Both), missing:true}),
{}
}
