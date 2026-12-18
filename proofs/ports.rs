verus! {
impl Demand {
    pub(crate) open spec fn expects(self,a:bool,f:Option<Integer>)->ResultDomain {
        if a && self is Original {ResultDomain::Original}
        else if let Some(i)=f {ResultDomain::Integer(i)}
        else if self is Truncated {ResultDomain::Integer(self.registered().unwrap())}
        else {ResultDomain::Inferred}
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
            let base=v.backward().registered().unwrap_or(if self is BigInt {Integer::I64}else{Integer::I32});
            let bounds=match v.forward().range { Range::Bounds(b)=>b, _=>arbitrary() };
            !(r is Numeric) && crate::numeric_spec::nearest(bounds.span(base.bounds()),r.fixed())
        }
        else {r is Original}
    }

    pub(crate) broadcast proof fn unique(self,v:ValueState,a:bool,f:Option<Integer>,x:ArgumentDomain,y:ArgumentDomain)
        requires #[trigger] self.compatible(v,a,f,x), #[trigger] self.compatible(v,a,f,y),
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
    pub(crate) open spec fn forwards(self,change:Option<(ValueState,ValueState)>,position:Option<usize>)->bool {
        let needed=match change {
            None=>true,
            Some((a,b))=>a.forward().payload()!=b.forward().payload(),
        };
        position==match self {Port::Input(i,_) if needed=>Some(i),_=>None}
    }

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
