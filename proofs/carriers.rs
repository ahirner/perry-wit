use crate::{Integer, carriers::{Range, Fact}, laws::Order};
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

impl Fact {
    pub(crate) open spec fn preserves(self,x:Integer)->bool {
        self is Numeric || self is Integer && self.fixed().unwrap().includes(x)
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
        &&& r is Bottom <==> self is Bottom && other is Bottom
        &&& self is Integer && other is Integer ==> r.preserves(self.fixed().unwrap()) && r.preserves(other.fixed().unwrap())
        &&& self.candidate(other) ==> (r is Integer || r is Numeric) && self.nearest(other,left,right,r.fixed())
        &&& !(self is Bottom || other is Bottom) && r is Integer ==> self.candidate(other)
        &&& self is Bottom ==> r==other
        &&& other is Bottom ==> r==self
    }

    pub(crate) open spec fn fixed(self)->Option<Integer> {
        match self {Self::Integer(d)=>Some(d),_=>None}
    }
}
}
