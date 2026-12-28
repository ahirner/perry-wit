use crate::domain::Values;
verus! {
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_push_map_commute, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
pub(crate) type Tags=Seq<(TypeOf,Ty)>;
pub(crate) open spec fn unique(s:Tags) -> bool {
    forall |i:int,j:int| 0<=i<j<s.len() ==> s[i].0!=s[j].0
}
impl TypeTable {
    pub(crate) open spec fn tag(&self,t:Ty)->Option<(TypeOf,Ty)> {
        match self.form(t) {
            TyKind::Object{index:None,..}=>Some((TypeOf::Object,t)),
            TyKind::Boolean|TyKind::BooleanLiteral(_)=>Some((TypeOf::Boolean,Ty::BOOLEAN)),
            TyKind::Number|TyKind::NumberLiteral(_)|TyKind::Int32=>Some((TypeOf::Number,Ty::NUMBER)),
            TyKind::String|TyKind::Literal(_)=>Some((TypeOf::String,Ty::STRING)),
            TyKind::BigInt=>Some((TypeOf::BigInt,Ty::BIGINT)),
            _=>None,
        }
    }
    pub(crate) open spec fn supported(&self,k:Class,s:Seq<Ty>)->bool {
        &&& k is Tagged || k is Callable || k is Record
        &&& forall |t| #[trigger] s.contains(t) ==> match self.form(t) {
            TyKind::Null|TyKind::Void|TyKind::Bottom|TyKind::Never=>true,
            kind=>if k is Tagged {self.tag(t).is_some()} else if k is Callable {kind is Func} else {kind matches TyKind::Object{index:None,..}},
        }
        &&& k is Tagged ==> forall |a,b| #[trigger] s.contains(a) && #[trigger] s.contains(b) &&
            self.tag(a).is_some() && self.tag(b).is_some() && self.tag(a).unwrap().0==self.tag(b).unwrap().0 ==> self.tag(a)==self.tag(b)
    }
    pub(crate) open spec fn collected(&self,k:Class,s:Seq<Ty>,r:Seq<PropertiesId>,c:Tags,f:Seq<FuncIdentity>)->bool {
        let forms=s.map_values(|t:Ty|self.form(t));
        &&& unique(c) && r.no_duplicates()
        &&& forall |p| #[trigger] r.contains(p) ==> forms.contains(TyKind::Object{props:p,index:None})
        &&& forall |p| #[trigger] f.contains(p) ==> forms.contains(TyKind::Func(p))
        &&& forall |p| #[trigger] c.contains(p) ==> s.map_values(|t:Ty|self.tag(t)).contains(Some(p))
        &&& forall |t:Ty| #[trigger] s.contains(t) ==> match (k,self.form(t)) {
            (_,TyKind::Null|TyKind::Void|TyKind::Bottom|TyKind::Never)=>true,
            (Class::Record,TyKind::Object{props:p,index:None})=>r.contains(p),
            (Class::Callable,TyKind::Func(id))=>f.contains(id),
            (Class::Tagged,_)=> self.tag(t) matches Some(pair) && c.contains(pair),
            _=>false,
        }
    }
    pub(crate) open spec fn combination(&self,k:Class,s:Seq<Ty>,free:Seq<bool>,body:Body)->bool {
        match body {
            Body::Values(c)=>k is Tagged && self.collected(k,s,seq![],c@,seq![]),
            Body::Functions(f)=>k is Callable && self.collected(k,s,seq![],seq![],f@),
            Body::One(_)=>false,
            _=> k is Record && exists |r:Seq<PropertiesId>| #[trigger] self.collected(k,s,r,seq![],seq![]) &&
                match body {
                    Body::Record(v)=>self.product(r,v) && !self.distinct_tags(r,free),
                    Body::Cases(c)=>c@.len()==r.len() && self.distinct_arms(r,c@,free),
                    _=>false,
                }
        }
    }
    pub(crate) open spec fn matches_set(self,a:Set<Ty>,need:Need,free:Seq<bool>,out:Decision)->bool {
        exists |s:Seq<Ty>| s.to_set()==a && #[trigger] self.decided(s,need,free,out)
    }
    pub(crate) closed spec fn decided(self,s:Seq<Ty>,need:Need,free:Seq<bool>,out:Decision)->bool {
        exists |v:Values| #[trigger] self.picks(s,need,free,v,out)
    }
    spec fn picks(self,s:Seq<Ty>,need:Need,free:Seq<bool>,v:Values,out:Decision)->bool {
        let b=v.present.unwrap();
        let c=b.class;
        let r=b.refinement;
        let single=match c {
            Class::Boolean=>Some(Ty::BOOLEAN),
            Class::Number=>Some(Ty::NUMBER),
            Class::Int32=>Some(Ty::INT32),
            Class::String=>Some(Ty::STRING),
            Class::BigInt=>Some(Ty::BIGINT),
            Class::Dynamic|Class::Open|Class::Callable|Class::Tagged=>None,
            _=>match r {Some(i)=>Some(Ty(i)),None=>None},
        };
        &&& self.envelope(s,v)
        &&& (out.access is Pending)==(v==Values::EMPTY && need !is Wit)
        &&& (out.access is Validate)==(need is Wit) && (need matches Need::Wit(t) ==> out.access==Access::Validate(t))
        &&& (out.access is Guard)==(need matches Need::Guest(t) && v!=Values::EMPTY && !self.accepts(t,s))
        &&& (out.access matches Access::Guard(t) ==> need==Need::Guest(t))
        &&& match out.storage {
            Storage::Empty(a)=>v.present.is_none() && v.reads(Values{present:None,absent:a,missing:false}),
            Storage::General=>v.present.is_some() && single.is_none() && !self.supported(c,s),
            Storage::Present(body,a)=>v.present.is_some() && v.reads(Values{present:v.present,absent:a,missing:false}) &&
                match single {
                    Some(t)=>body==Body::One(t),
                    None=>self.combination(c,s,free,body),
                }
        }
    }
}
}
