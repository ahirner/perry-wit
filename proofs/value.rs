use crate::{laws::{Order,advanced,least},absence::{null,undefined}};
verus! {
impl Order<()> for Width {
    open(crate) spec fn le(self,c:(),b:Self)->bool {
        forall |x:Integer| #[trigger] b.allows(x) ==> self.allows(x)
    }

    open(crate) spec fn level(self,c:())->nat {
        match self {
            Self::Mixed=>5,
            Self::Fixed(i)=>if i.width()==8 {1} else if i.width()==16 {2} else if i.width()==32 {3} else {4},
        }
    }

    proof fn ordered(self,c:(),b:Self,d:Self) {
        if let Self::Fixed(i)=b {assert(b.allows(i));}
        if let Self::Fixed(i)=self {assert(self.allows(i));}
    }
}

impl Width {
    pub(crate) open spec fn allows(self,t:Integer)->bool {
        match self {
            Self::Fixed(i)=>t.includes(i),
            Self::Mixed=>false,
        }
    }
}

impl Demand {
    pub(crate) open spec fn requested(self)->Option<Width> {
        match self {Self::Truncated(x)=>Some(x),Self::Observed(x)=>x,_=>None}
    }

    pub(crate) open spec fn allows(self,t:Integer)->bool {
        self.requested().is_some() ==> self.requested().unwrap().allows(t)
    }

    pub(crate) open spec fn strength(self)->nat {
        match self {Self::None=>0, Self::Truncated(_)=>1, Self::Observed(_)=>2, Self::Original=>3}
    }
}

impl Order<()> for Demand {
    open(crate) spec fn le(self,_:(),other:Self)->bool {
        self.strength()<=other.strength() && (other is Original ||
            self.requested().le((),other.requested()))
    }

    open(crate) spec fn level(self,_:())->nat {
        match self {
            Self::None=>0,
            Self::Truncated(w)=>w.level(()),
            Self::Observed(w)=>1+if w.is_some(){w.unwrap().level(())}else{0nat},
            Self::Original=>7,
        }
    }

    proof fn ordered(self,env:(),b:Self,c:Self) {
        self.requested().ordered((),b.requested(),c.requested());
        b.requested().ordered((),self.requested(),None);
    }
}

impl Demand {
    pub(crate) open spec fn registered(self,result:Option<Integer>)->bool {
        exists |n:Option<Integer>| self.projection(n) &&
            (n.is_some()==result.is_some()) && (n.is_some() ==> {
                let d=n.unwrap();
                let r=result.unwrap();
                &&& r.includes(d)
                &&& r.width()==if d.width()<=32 {32nat}else{64nat}
                &&& (r.lower()<0)==(d.lower()<0)
            })
    }

    pub(crate) open spec fn projection(self,result:Option<Integer>)->bool {
        &&& self is Observed && result.is_some() ==> self.allows(result.unwrap())
        &&& match self.requested() {
            Some(Width::Fixed(i))=>result==Some(i),
            Some(Width::Mixed)=>if self is Observed {result.is_none()} else {result==Some(Integer::U64)},
            None=>result.is_none(),
        }
    }
}

impl Outcomes {
    pub(crate) closed spec fn mask(self)->u8 {self.0}
}

impl Order<()> for Presence {
    open(crate) spec fn le(self,c:(),b:Self)->bool {
        (self.present ==> b.present) && self.absent.le(c,b.absent)
    }
    open(crate) spec fn level(self,c:())->nat { self.absent.level(c)+if self.present {1nat} else {0nat} }
    proof fn ordered(self,c:(),b:Self,d:Self) {self.absent.ordered(c,b.absent,d.absent);}
}

impl Presence {
    pub(crate) open spec fn contains_any(self,a:Absence)->bool {
        null(Some(a)) && null(self.absent) || undefined(Some(a)) && undefined(self.absent)
    }
    pub(crate) open spec fn tested(self,a:Absence,truth:bool)->bool {
        &&& self.present==!truth
        &&& null(self.absent)==(truth==null(Some(a)))
        &&& undefined(self.absent)==(truth==undefined(Some(a)))
    }
    pub(crate) open spec fn meet(self,a:Self,b:Self)->bool {
        &&& self.present==(a.present && b.present)
        &&& null(self.absent)==(null(a.absent) && null(b.absent))
        &&& undefined(self.absent)==(undefined(a.absent) && undefined(b.absent))
    }
}

impl ValueState {
    pub(crate) closed spec fn forward(self)->ValueFacts {self.facts}
    pub(crate) closed spec fn backward(self)->Demand {self.demand}

    pub(crate) open spec fn updated(self,x:ValueFacts,specialize:bool,y:Self,report:(bool,bool))->bool {
        &&& self.backward()==y.backward()
        &&& self.forward().merged(x, if specialize && !(self.backward() is Original) {
            Representation::Specialized
        } else { Representation::Original }, y.forward(), report)
    }

    pub(crate) closed spec fn required(self,incoming:Demand,next:Self,changed:bool)->bool {
        &&& advanced(self.demand,incoming,next.demand,changed)
        &&& next.facts.domain == if changed && next.demand is Original { Fact::Original } else { self.facts.domain }
        &&& next.facts.range == self.facts.range && next.facts.presence==self.facts.presence
        &&& next.facts.regex == self.facts.regex && next.facts.outcome == self.facts.outcome
        &&& !changed ==> self==next
    }
}

impl Representation {
    pub(crate) open spec fn candidate(self,domain:Fact,d:Integer)->bool {
        self is Storage || self is Specialized && domain is Literal
            || domain is Integer && d.includes(domain.fixed().unwrap())
    }

    pub(crate) open spec fn project(self,domain:Fact)->Fact {
        if self is Original && domain is Numeric { Fact::Original } else {domain}
    }
}

impl ValueFacts {
    pub(crate) open spec fn merged(self,other:Self,r:Representation,y:Self,report:(bool,bool))->bool {
        &&& report.0==(self!=y)
        &&& exists |d:Fact| self.domain.combined(other.domain,self.range,other.range,d) && y.domain==r.project(d)
        &&& y.domain is Bottom <==> self.domain is Bottom && other.domain is Bottom
        &&& y.range.legal(())
        &&& forall |n:int| (#[trigger] self.range.admits(n) || #[trigger] other.range.admits(n)) ==> y.range.admits(n)
        &&& y.expanded==(self.expanded || self.range is Bounds && other.range is Bounds && !other.range.le((),self.range))
        &&& forall |i:Integer| #[trigger] self.range.inside(i) && other.range.inside(i) && r.candidate(y.domain,i) ==> y.range.inside(i)
        &&& report.1 ==> y.expanded && (self.expanded || r is Storage)
        &&& !report.1 ==> least((),self.range,other.range,y.range)
        &&& least((),self.presence,other.presence,y.presence)
        &&& y.outcome.mask()==(self.outcome.mask() | other.outcome.mask())
        &&& least((),self.regex,other.regex,y.regex)
    }

    pub(crate) open spec fn comparable(self,other:Self,optional:bool,out:Option<Integer>)->bool {
        if !optional && self.domain.candidate(other.domain) {
            self.domain.nearest(other.domain,self.range,other.range,out)
        } else { out.is_none() }
    }
}

impl ResultDomain {
    pub(crate) open spec fn returned(self,x:ValueFacts,declared:Option<Integer>,is_export:bool,
        y:ValueFacts,d:Demand)->bool {
        &&& x.outcome==y.outcome && x.presence==y.presence && x.regex==y.regex
        &&& y.range.legal(())
        &&& d is Truncated <==> !(self is Original) && (declared.is_some() || self is Integer)
        &&& d is Observed ==> d.requested().is_none()
        &&& self is Original ==> y.domain is Original && y.range==x.range && d is Observed
        &&& !(self is Original) && declared.is_some() ==> {
            let width=declared.unwrap();
            &&& d==Demand::Truncated(Width::Fixed(width))
            &&& y.domain==Fact::Integer(width)
            &&& x.range.converted_value(x.domain,width,y.range)
        }
        &&& declared.is_none() ==> {
            &&& y.range==x.range
            &&& match self {
                Self::Integer(width)=> {
                    &&& d==Demand::Truncated(Width::Fixed(width))
                    &&& if x.domain is Literal {
                        x.domain.combined(Fact::Integer(width),x.range,Range::Bottom,y.domain)
                    } else { y.domain==x.domain }
                }
                Self::Inferred => y==x && if is_export {d is Observed} else {d is None},
                Self::Original => true,
            }
        }
    }
}
}
