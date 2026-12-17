use super::Width;

verus! {
pub(crate) open spec fn wide(i:Integer)->Integer {
    if i.width()>=32 { i } else if i.lower()<0 {Integer::I32} else {Integer::U32}
}

impl Demand {
    pub(crate) open spec fn expects(self,a:bool,f:Option<Integer>)->ResultDomain {
        if a && self is Original {ResultDomain::Original}
        else if f.is_some() {ResultDomain::Integer(f.unwrap())}
        else {
            match self {
                Self::Truncated(Width::Fixed(x))=>ResultDomain::Integer(wide(x)),
                Self::Truncated(Width::Mixed)=>ResultDomain::Integer(Integer::U64),
                _=>ResultDomain::Inferred,
            }
        }
    }
}

impl ArgumentDomain {
    pub(crate) open spec fn bits(self)->nat {
        match self {Self::Integer(i)=>i.width(),_=>0}
    }
}

impl ValueState {
    pub(crate) open spec fn floor(self,kind:Argument)->Integer {
        match self.backward() {
            Demand::Truncated(Width::Mixed)=>Integer::U64,
            Demand::Truncated(Width::Fixed(i))|Demand::Observed(Some(Width::Fixed(i)))=>wide(i),
            _=>if kind is BigInt {Integer::I64}else{Integer::I32},
        }
    }
}

impl Argument {
    pub(crate) open spec fn compatible(self,v:ValueState,a:bool,f:Option<Integer>,r:ArgumentDomain)->bool {
        let d=v.forward().domain;
        if f.is_some(){r==ArgumentDomain::Integer(f.unwrap())}
        else if self is Promise {r is Original}
        else if !a && (d is Numeric || self is Optional && d is Integer && d.fixed().unwrap().width()==64) {r is Numeric}
        else if self is Optional {r is Original}
        else if d is Integer {r==ArgumentDomain::Integer(d.fixed().unwrap())}
        else if d is Literal && v.forward().range is Bounds {
            let base=v.floor(self);
            let range=v.forward().range;
            &&& r is Integer ==> {
                let t=match r {ArgumentDomain::Integer(i)=>i,_=>base};
                t.includes(base) && range.inside(t) && (t.lower()<0)==(base.lower()<0 || match range {Range::Bounds(i)=>i.lower<0,_=>false})
            }
            &&& !(r is Numeric)
            &&& forall|u:Integer| #[trigger] u.includes(base) && range.inside(u) ==>
                r is Integer && r.bits()<=u.width()
        }
        else {r is Original}
    }

    pub(crate) proof fn unique(self,v:ValueState,a:bool,f:Option<Integer>,x:ArgumentDomain,y:ArgumentDomain)
        requires self.compatible(v,a,f,x),self.compatible(v,a,f,y),
        ensures x==y,
    {}
}

pub(crate) open spec fn requested(xs:Seq<Option<Integer>>,p:usize)->Option<Integer> {
    if p<xs.len(){xs[p as int]}else{None}
}

impl Contract<'_> {
    pub(crate) open spec fn accepts(self,i:usize,k:Argument,v:ValueState,d:ArgumentDomain)->bool {
        k.compatible(v,self.asynchronous,requested(self.args@,i),d)
    }
    pub(crate) open spec fn requires_result(self,i:usize,d:Demand)->ResultDomain {
        d.expects(self.asynchronous,requested(self.results@,i))
    }
}

impl Port {
    pub(crate) open spec fn step(self,c:Contract,first:ValueState,last:ValueState,d:Option<Delta>)->bool {
        match self {
            Self::Local=> d.is_none(),
            Self::Input(i,kind)=>{
                exists |x:ArgumentDomain,y:ArgumentDomain|
                    #[trigger] c.accepts(i,kind,first,x) && #[trigger] c.accepts(i,kind,last,y)
                    && d==if x==y{None}else{Some(Delta::Input(i,x,y))}
            }
            Self::Output(i)=>{
                let x=c.requires_result(i,first.backward());
                let y=c.requires_result(i,last.backward());
                d==if x==y{None}else{Some(Delta::Output(i,x,y))}
            }
        }
    }
}
}
