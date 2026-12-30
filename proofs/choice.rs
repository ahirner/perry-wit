use crate::{domain::Values,law::Order};
verus! {
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_push_map_commute, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
impl Need {
    pub(crate) open spec fn boundary(self,a:Access)->bool {
        match self {Need::Wit(t)=>a==Access::Validate(t),_=>a !is Validate}
    }
}
impl TypeTable {
    pub(crate) open spec fn general(self,n:Need,d:Decision)->Decision {
        Decision{ storage:crate::Carrier{present:Storage::Typed(self.registers.dynamic),absent:d.storage.absent},
            access:match n { Need::Guest(t)=>Access::Guard(t),_=>d.access } }
    }

    pub(crate) closed spec fn scalar(&self,p:Primitive)->pliron::r#type::TypeHandle {
        let m=self.registers;
        match p {
                        Primitive::Boolean=>m.boolean,Primitive::String=>m.string,Primitive::BigInt=>m.bigint,
                        Primitive::Int32=>m.integer,Primitive::Number=>m.number,
                    }
    }

    spec fn tag(&self,t:Ty)->Option<Primitive> {
        match self.bound(t).present {
            Some(crate::domain::Bound{class:Class::Scalar(p),..}) => Some(if p is Int32 {Primitive::Number} else {p}),
            _=>None,
        }
    }
    spec fn supported(&self,k:Class,s:Seq<Ty>)->bool {
        &&& k is Tagged || k is Record
        &&& forall |t| #[trigger] s.contains(t) ==> match self.form(t) {
            TyKind::Null|TyKind::Void|TyKind::Bottom|TyKind::Never=>true,
            TyKind::Fixed(Aggregate::Record(_))=> true,
            _=>k is Tagged && self.tag(t).is_some(),
        }
    }
    spec fn collected(&self,k:Class,s:Seq<Ty>,r:Seq<PropertiesId>,c:Seq<Primitive>)->bool {
        let forms=s.map_values(|t:Ty|self.form(t));
        &&& c.no_duplicates() && r.no_duplicates()
        &&& k !is Tagged ==> c.len()==0
        &&& forall |p| #[trigger] r.contains(p) ==> forms.contains(TyKind::Fixed(Aggregate::Record(p)))
        &&& forall |p| #[trigger] c.contains(p) ==> s.map_values(|t:Ty|self.tag(t)).contains(Some(p))
        &&& forall |t:Ty| #[trigger] s.contains(t) ==> match (k,self.form(t)) {
            (_,TyKind::Null|TyKind::Void|TyKind::Bottom|TyKind::Never)=>true,
            (Class::Record|Class::Tagged,TyKind::Fixed(Aggregate::Record(p)))=>r.contains(p),
            (Class::Tagged,_)=> self.tag(t) matches Some(pair) && c.contains(pair),
            _=>false,
        }
    }
    spec fn combination(&self,k:Class,s:Seq<Ty>,body:Body)->bool {
        exists |r:Seq<PropertiesId>,c:Seq<Primitive>|
            #[trigger] self.collected(k,s,r,c) && match body {
                Body::List(_)|Body::Promise(_)=>false,
                Body::Values(a,v)=>c==a@ && self.product(r,v) &&
                    (k is Tagged || (k is Record && !self.distinct_tags(r))),
                Body::Cases(a)=> k is Record &&
                    a@.len()==r.len() && self.distinct_arms(r,a@),
            }
    }
    pub(crate) open spec fn permits_access(self,s:Seq<Ty>,need:Need,v:Values,a:Access)->bool {
        &&& (a is Pending)==(v==Values::EMPTY && need !is Wit)
        &&& need.boundary(a)
        &&& (a is Guard)==(need matches Need::Guest(t) && v!=Values::EMPTY && !self.accepts(t,s))
        &&& (a matches Access::Guard(t) ==> need==Need::Guest(t))
    }
    pub(crate) open spec fn authorizes(self,s:Seq<Ty>,need:Need,a:Access)->bool {
        exists |v:Values| #[trigger] self.permits_access(s,need,v,a) && self.envelope(s,v)
    }
    pub(crate) proof fn recheck(self,s:Seq<Ty>,r:Seq<Ty>,old:Need,d:Decision,n:Need,a:Access)
        requires self.decided(s,old,d),s.to_set()==r.to_set(),self.authorizes(r,n,a)
        ensures self.decided(s,n,Decision{access:a,..d})
    {
        broadcast use Seq::<_>::to_set_ensures;
        let x=choose |v:Values| #[trigger] self.picks(s,old,v,d);
        let y=choose |v:Values| #[trigger] self.permits_access(r,n,v,a) && self.envelope(r,v);
        x.ordered(y,x);
        y.ordered(x,y);
        s.to_set_ensures();r.to_set_ensures();
        assert forall |t:Ty| #[trigger] s.contains(t) implies r.contains(t) by {assert(s.to_set().contains(t));}
        assert forall |t:Ty| #[trigger] r.contains(t) implies s.contains(t) by {assert(r.to_set().contains(t));}
        assert(x.le(y));assert(y.le(x));
        assert(x==y);
        assert(self.picks(s,n,x,Decision{access:a,..d}));
    }
    pub(crate) open spec fn decided(self,s:Seq<Ty>,need:Need,out:Decision)->bool {
        &&& exists |v:Values| #[trigger] self.picks(s,need,v,out)
        &&& need.boundary(out.access)
        &&& !(out.storage.present matches Storage::Composite(_,Some(_)))
    }
    pub(crate) closed spec fn picks(self,s:Seq<Ty>,need:Need,v:Values,out:Decision)->bool {
        let b=v.present.unwrap();
        let c=b.class;
        let r=b.refinement;
        let single=c !is Scalar && c !is Dynamic && c !is Open && c !is Callable && c !is Tagged && r.is_some();
        &&& self.envelope(s,v)
        &&& self.permits_access(s,need,v,out.access)
        &&& v.reads(Values{present:v.present,absent:out.storage.absent,missing:false})
        &&& if v.present is Some && single {
            let m=self.registers;
            let stored=out.storage.present;
            match self.form(Ty(r.unwrap())) {
                TyKind::Fixed(shape)=>stored==Storage::Fixed(shape),
                TyKind::Promise(t,e)=>stored==Storage::Promise(t,e),
                TyKind::WitCarrier(h)=>stored==Storage::Typed(h),
                TyKind::Regex(_)=>stored==Storage::Typed(m.regex),
                TyKind::BoxedReason=>stored==Storage::Typed(m.exception),
                _=>stored==Storage::Typed(m.dynamic),
            }
        } else if let Storage::Composite(body,None)=out.storage.present {
            v.present.is_some() && self.combination(c,s,*body)
        } else {
            let m=self.registers;
            out.storage.present matches Storage::Typed(h) && (
                if v.present is None {h==m.never} else if let Class::Scalar(p)=c {
                    h==self.scalar(p)
                } else {!self.supported(c,s) && h==m.dynamic}
            )
        }
    }
}
}
