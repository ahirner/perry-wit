use crate::domain::Values;
verus! {
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_push_map_commute, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
spec fn bound(f:Seq<FuncIdentity>)->bool {
    exists |i:int| 0<=i<f.len() && #[trigger] f[i] is Capturing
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
        &&& k is Tagged || k is Callable || k is Record
        &&& forall |t| #[trigger] s.contains(t) ==> match self.form(t) {
            TyKind::Null|TyKind::Void|TyKind::Bottom|TyKind::Never=>true,
            TyKind::Object{index:None,..}=> k !is Callable,
            kind=>if k is Tagged { self.tag(t).is_some() } else { k is Callable && kind is Func },
        }
    }
    spec fn collected(&self,k:Class,s:Seq<Ty>,r:Seq<PropertiesId>,c:Seq<Primitive>,f:Seq<FuncIdentity>)->bool {
        let forms=s.map_values(|t:Ty|self.form(t));
        &&& c.no_duplicates() && r.no_duplicates()
        &&& k !is Tagged ==> c.len()==0
        &&& k !is Callable ==> f.len()==0
        &&& k is Callable ==> r.len()==0
        &&& forall |p| #[trigger] r.contains(p) ==> forms.contains(TyKind::Object{props:p,index:None})
        &&& forall |p| #[trigger] f.contains(p) ==> forms.contains(TyKind::Func(p))
        &&& forall |p| #[trigger] c.contains(p) ==> s.map_values(|t:Ty|self.tag(t)).contains(Some(p))
        &&& forall |t:Ty| #[trigger] s.contains(t) ==> match (k,self.form(t)) {
            (_,TyKind::Null|TyKind::Void|TyKind::Bottom|TyKind::Never)=>true,
            (Class::Record|Class::Tagged,TyKind::Object{props:p,index:None})=>r.contains(p),
            (Class::Callable,TyKind::Func(id))=>f.contains(id),
            (Class::Tagged,_)=> self.tag(t) matches Some(pair) && c.contains(pair),
            _=>false,
        }
    }
    spec fn combination(&self,k:Class,s:Seq<Ty>,body:Body)->bool {
        exists |r:Seq<PropertiesId>,c:Seq<Primitive>,f:Seq<FuncIdentity>|
            #[trigger] self.collected(k,s,r,c,f) && match body {
                Body::List(_)=>false,
                Body::Functions{targets:v,environment:e}=>k is Callable && f==v@ && e==bound(f),
                Body::Values(a,v)=>c==a@ && self.product(r,v) &&
                    (k is Tagged || (k is Record && !self.distinct_tags(r))),
                Body::Cases(a)=> k is Record &&
                    a@.len()==r.len() && self.distinct_arms(r,a@),
            }
    }
    pub(crate) open spec fn decided(self,s:Seq<Ty>,need:Need,out:Decision)->bool {
        &&& exists |v:Values| #[trigger] self.picks(s,need,v,out)
        &&& need matches Need::Wit(t) ==> out.access==Access::Validate(t)
        &&& !(out.storage.present matches Storage::Composite(_,Some(_)))
    }
    pub(crate) closed spec fn picks(self,s:Seq<Ty>,need:Need,v:Values,out:Decision)->bool {
        let b=v.present.unwrap();
        let c=b.class;
        let r=b.refinement;
        let single=c !is Scalar && c !is Dynamic && c !is Open && c !is Callable && c !is Tagged && r.is_some();
        &&& self.envelope(s,v)
        &&& (out.access is Pending)==(v==Values::EMPTY && need !is Wit)
        &&& (out.access is Validate)==(need is Wit) && (need matches Need::Wit(t) ==> out.access==Access::Validate(t))
        &&& (out.access is Guard)==(need matches Need::Guest(t) && v!=Values::EMPTY && !self.accepts(t,s))
        &&& (out.access matches Access::Guard(t) ==> need==Need::Guest(t))
        &&& v.reads(Values{present:v.present,absent:out.storage.absent,missing:false})
        &&& if v.present is Some && single {
            let m=self.registers;
            let stored=out.storage.present;
            match self.form(Ty(r.unwrap())) {
                TyKind::Object{props,index:None}=>stored==Storage::Fixed(Aggregate::Record(props)),
                TyKind::Tuple(items)=>stored==Storage::Fixed(Aggregate::Tuple(items)),
                TyKind::Array(item)=>stored==Storage::Fixed(Aggregate::Array(item)),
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
