use crate::{Integer, carriers::{ArgumentDomain, Range, Fact}, laws::Order};
use vstd::prelude::*;

verus! {
impl Order<()> for Range {
    open(crate) spec fn legal(self,c:())->bool {
        match self { Self::Bounds(a) => a.lower <= a.upper, _=>true }
    }
    open(crate) spec fn le(self,c:(),other:Self)->bool {
        match (self,other) {
            (Self::Bottom,_)|(_,Self::Unknown)=>true,
            (Self::Bounds(a),Self::Bounds(b))=>b.lower<=a.lower && a.upper<=b.upper,
            _=>false,
        }
    }
    open(crate) spec fn level(self,c:())->nat {
        match self {
            Self::Bottom=>0,
            Self::Bounds(a)=>(a.upper - a.lower + 1) as nat,
            Self::Unknown=>(i128::MAX as int - i128::MIN as int + 2) as nat,
        }
    }
    proof fn ordered(self,c:(),b:Self,d:Self) {}
}

impl Range {
    pub(crate) open spec fn consecutive(self)->bool {
        match self {Self::Bounds(a)=>-9007199254740992<=a.lower && a.upper<=9007199254740992,_=>self is Bottom}
    }

    pub(crate) open spec fn inside(self,x:Integer)->bool {
        match self {Self::Bottom=>true,Self::Bounds(i)=>x.contains(i),Self::Unknown=>false}
    }

    pub(crate) open spec fn admits(self,x:int)->bool {
        match self {
            Self::Unknown=>true,
            Self::Bottom=>false,
            Self::Bounds(a)=>a.lower<=x<=a.upper,
        }
    }

    pub(crate) open spec fn compatible(self,h:crate::Interval,r:crate::Interval)->bool {
        forall |i:Integer| #[trigger] i.contains(h) && self.inside(i) ==> i.contains(r)
    }

    pub(crate) proof fn compatible_span(self,h:crate::Interval,s:crate::Interval)
        requires h.span(s)==s, self.le((),Self::Bounds(s)),
        ensures forall |r:crate::Interval| #[trigger] self.compatible(h,r) ==> s.carriers_preserved(r),
    {
        assert forall |r:crate::Interval| #[trigger] self.compatible(h,r) implies s.carriers_preserved(r) by {
            assert forall |i:Integer| #[trigger] i.contains(s) implies i.contains(r) by {
                assert(i.contains(h));
            }
        }
    }

    pub(crate) open spec fn accelerated(self,hull:Self,floor:Self,result:Self)->bool {
        if let (Self::Bounds(a),Self::Bounds(h),Self::Bounds(b))=(self,hull,result) {
            &&& (a.lower==h.lower ==> b.lower==a.lower) && (a.upper==h.upper ==> b.upper==a.upper)
            &&& forall |r:crate::Interval| #[trigger] floor.compatible(h,r) ==>
                (a.lower>h.lower ==> b.lower<=r.lower) && (a.upper<h.upper ==> r.upper<=b.upper)
        } else {result==hull}
    }

    pub(crate) proof fn joined(self,other:Self,hull:Self)
        requires crate::laws::least((),self,other,hull),
        ensures forall |i:Integer| #[trigger] self.inside(i) && other.inside(i) ==> hull.inside(i),
    {
        assert forall |i:Integer| #[trigger] self.inside(i) && other.inside(i) implies hull.inside(i) by {
            assert(self.le((),Self::Bounds(i.bounds())));
        }
    }

    pub(crate) proof fn precision(self,other:Self)
        requires self.legal(()), other.legal(()),
        ensures self.le((),other) == forall |x:int| #[trigger] self.admits(x) ==> other.admits(x),
    {
        if self is Unknown {assert(self.admits(i128::MAX as int + 1));}
        if let Self::Bounds(a)=self {
            assert(self.admits(a.lower as int));
            assert(self.admits(a.upper as int));
        }
    }

    pub(crate) open spec fn converted_value(self,f:Fact,i:Integer,out:Self)->bool {
        &&& out.legal(()) && out.inside(i)
        &&& !(f is Original || f is Numeric) ==> self.conversion(i,out)
        &&& f is Original || f is Numeric ==> forall |v:int| i.lower()<=v<=i.upper() ==> #[trigger] out.admits(v)
    }

    pub(crate) open spec fn conversion(self,i:Integer,out:Self)->bool {
        &&& out.legal(()) && out.inside(i)
        &&& self.inside(i) ==> out==self
        &&& forall |x:int,y:int| #[trigger] self.admits(x) && i.lower()<=y<=i.upper() &&
            (i.lower()<=x<=i.upper() ==> y==x) ==> #[trigger] out.admits(y)
    }


}

impl ArgumentDomain {
    pub(crate) open spec fn fixed(self)->Option<Integer> {
        match self {Self::Integer(d)=>Some(d),_=>None}
    }
}

impl Fact {
    pub(crate) open spec fn lossless(self)->bool {
        self is Numeric || self is Integer && !Range::Bounds(self.fixed().unwrap().bounds()).consecutive()
    }

    pub(crate) open spec fn matches_at(self,s:Range,i:Integer)->bool {
        match self {
            Self::Integer(d)=>i.includes(d),
            Self::Literal=>s.inside(i),
            _=>false,
        }
    }

    pub(crate) open spec fn candidate(self,other:Self)->bool {
        self is Integer && (other is Integer || other is Literal) || other is Integer && self is Literal
    }

    pub(crate) open spec fn nearest(self,other:Self,l:Range,r:Range,out:Option<Integer>)->bool {
        &&& out.is_some() ==> self.matches_at(l,out.unwrap()) && other.matches_at(r,out.unwrap())
        &&& forall |u:Integer| #[trigger] self.matches_at(l,u) && other.matches_at(r,u)
            ==> out.is_some() && out.unwrap().width()<=u.width()
        &&& self is Integer && other is Integer ==>
            forall |u:Integer| #[trigger] self.matches_at(l,u) && other.matches_at(r,u)
                ==> out.is_some() && u.includes(out.unwrap())
    }

    pub(crate) open spec fn combined(self,other:Self,left:Range,right:Range,r:Self)->bool {
        &&& self.lossless() || other.lossless() ==> r.lossless()
        &&& if self is Bottom {r==other} else if other is Bottom {r==self}
            else if self.candidate(other) {
                (r is Integer || r is Numeric) && self.nearest(other,left,right,r.fixed())
            } else {
                &&& r is Numeric || r is Literal || r is Original
                &&& r is Numeric <==> self.lossless() || other.lossless()
                &&& r is Literal <==> self is Literal && other is Literal
            }
    }

    pub(crate) open spec fn fixed(self)->Option<Integer> {
        match self {Self::Integer(d)=>Some(d),_=>None}
    }
}
}
