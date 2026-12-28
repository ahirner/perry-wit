use crate::domain::Values;
verus! {
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push};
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
    pub(crate) open spec fn supported(&self,k:Payload,s:Seq<Ty>,free:Set<usize>)->bool {
        &&& k is Tags || k is Functions || k is Records
        &&& forall |t| #[trigger] s.contains(t) ==> match self.form(t) {
            TyKind::Null|TyKind::Void|TyKind::Bottom|TyKind::Never=>true,
            kind=>if k is Tags {self.tag(t).is_some()} else if k is Functions {kind is Func} else {kind matches TyKind::Object{index:None,..}},
        }
        &&& k is Tags ==> forall |a,b| #[trigger] s.contains(a) && #[trigger] s.contains(b) &&
            self.tag(a).is_some() && self.tag(b).is_some() && self.tag(a).unwrap().0==self.tag(b).unwrap().0 ==> self.tag(a)==self.tag(b)
    }
    pub(crate) open spec fn collected(&self,k:Payload,s:Seq<Ty>,r:Seq<PropertiesId>,c:Tags,f:Seq<FuncIdentity>)->bool {
        &&& unique(c) && r.no_duplicates()
        &&& forall |p| #[trigger] r.contains(p) ==> exists |t| #[trigger] s.contains(t) && self.form(t)==(TyKind::Object{props:p,index:None})
        &&& forall |p| #[trigger] c.contains(p) ==> exists |t| #[trigger] s.contains(t) && self.tag(t)==Some(p)
        &&& forall |t:Ty| #[trigger] s.contains(t) ==> match (k,self.form(t)) {
            (_,TyKind::Null|TyKind::Void|TyKind::Bottom|TyKind::Never)=>true,
            (Payload::Records,TyKind::Object{props:p,index:None})=>r.contains(p),
            (Payload::Functions,TyKind::Func(id))=>f.contains(id),
            (Payload::Tags,_)=> self.tag(t) matches Some(pair) && c.contains(pair),
            _=>false,
        }
    }
    pub(crate) open spec fn combination(&self,k:Payload,s:Seq<Ty>,free:Set<usize>,body:Body)->bool {
        match body {
            Body::Values(c)=>k is Tags && self.collected(k,s,seq![],c@,seq![]),
            Body::Functions(f)=>k is Functions && self.collected(k,s,seq![],seq![],f@),
            Body::One(_)=>false,
            _=> k is Records && exists |r:Seq<PropertiesId>| #[trigger] self.collected(k,s,r,seq![],seq![]) &&
                match body {
                    Body::Result(payloads)=> forall |i:int| 0<=i<r.len() ==> {
                        let fields=self.data.props(#[trigger] r[i]);
                        self.encodes(fields,free,crate::representation::Label::Status(true),payloads[0]) ||
                        self.encodes(fields,free,crate::representation::Label::Status(false),payloads[1])
                    },
                    Body::Record(v)=>self.product(r,v) && !self.distinct_tags(r,free),
                    Body::Variants(c)=>c@.len()==r.len() && self.distinct_arms(r,c@,free),
                    _=>false,
                }
        }
    }
    pub(crate) open spec fn chosen(&self,s:Seq<Ty>,free:Set<usize>,l:Layout,p:UnionPlan)->bool {
        let general = p.body==Body::One(Ty::DYNAMIC) && p.absent.is_none();
        match l {
            Layout::Pending => p.body==Body::One(Ty::NEVER) && p.absent.is_none(),
            Layout::Absent(a)=>p.body==Body::One(Ty::NEVER) && p.absent==Some(a),
            Layout::General=>general,
            Layout::Present(k,a) => {
                let plain = match k {
                    Payload::Boolean=>Some(Ty::BOOLEAN),
                    Payload::Int32=>Some(Ty::INT32),
                    Payload::Number=>Some(Ty::NUMBER),
                    Payload::String=>Some(Ty::STRING),
                    Payload::BigInt=>Some(Ty::BIGINT),
                    Payload::Exact(id)=>Some(Ty(id)),
                    _=>None,
                };
                match plain {
                    Some(t)=>p.body==Body::One(t) && p.absent==a,
                    None=>(general && !self.supported(k,s,free)) || (p.absent==a && self.combination(k,s,free,p.body))
                }
            }
        }
    }
}
}
