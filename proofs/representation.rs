use crate::ObjectProp;
verus! {
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, vstd::seq_lib::lemma_seq_take_contains};

impl Label {
    pub(crate) open spec fn separate(self,other:Self) -> bool {
        self!=other && (self is Named)==(other is Named)
    }
}
impl FuncIdentity {
    pub(crate) open spec fn erased(self, free:Seq<bool>) -> bool {
        self.capture_owner is None && self.template.0<free.len() && free[self.template.0 as int]
    }
}
impl TypeTable {
    pub(crate) open spec fn encodes(&self,fields:Seq<ObjectProp>,free:Seq<bool>,label:Label,payload:Option<Ty>)->bool {
        let header=|f:ObjectProp| match label {
            Label::Named(name)=> self.spelling(f.name)==b"tag"@ && self.form(f.ty)==TyKind::Literal(name),
            Label::Status(ok)=> self.spelling(f.name)==b"ok"@ && self.form(f.ty)==TyKind::BooleanLiteral(ok),
        };
        let key=match label {
            Label::Named(_)=> b"val"@,
            Label::Status(true)=> b"value"@,
            Label::Status(false)=> b"error"@,
        };
        &&& self.total_arm(fields,free)
        &&& exists |f| #[trigger] fields.contains(f) && header(f)
        &&& payload matches Some(t) ==> exists |f:ObjectProp| #[trigger] fields.contains(f) && self.spelling(f.name)==key && f.ty==t && !self.erases(t,free)
        &&& forall |f:ObjectProp| #[trigger] fields.contains(f) && !self.erases(f.ty,free)
            ==> header(f) || (self.spelling(f.name)==key && payload==Some(f.ty))
    }

    pub(crate) open spec fn tagged(&self,p:PropertiesId,free:Seq<bool>,label:Label)->bool {
        let fields=self.data.props(p);
        exists |x| #[trigger] self.encodes(fields,free,label,x)
    }
    pub(crate) open spec fn encodable(&self,p:PropertiesId,free:Seq<bool>)->bool {
        exists |label| #[trigger] self.tagged(p,free,label)
    }
    pub(crate) open spec fn distinct_tags(&self,r:Seq<PropertiesId>,free:Seq<bool>)->bool {
        &&& forall |i:int| 0<=i<r.len() ==> self.encodable(#[trigger] r[i],free)
        &&& forall |i:int,j:int,l,h| 0<=i<j<r.len() && #[trigger] self.tagged(r[i],free,l) && #[trigger] self.tagged(r[j],free,h) ==> l.separate(h)
    }
    pub(crate) open spec fn distinct_arms(&self,records:Seq<PropertiesId>,cases:Seq<Branch>,free:Seq<bool>) -> bool {
        forall |i:int| 0<=i<cases.len() ==> {
            let fields=self.data.props(records[i]);
            let (label,value)=#[trigger] cases[i];
            &&& self.encodes(fields,free,label,value)
            &&& forall |j:int| 0<=j<i ==> (#[trigger] cases[j]).0.separate(label)
        }
    }
    pub(crate) open spec fn erases(&self,ty:Ty,free:Seq<bool>) -> bool {
        self.form(ty) matches TyKind::Func(f) && f.erased(free)
    }
    /// A closed case has no encoding for a missing runtime field.
    pub(crate) open spec fn total_arm(&self, fields:Seq<ObjectProp>, free:Seq<bool>) -> bool {
        forall |f:ObjectProp| #[trigger] fields.contains(f) && !self.erases(f.ty, free) ==> !f.optional
    }
    pub(crate) open spec fn parts(&self,fields:Seq<ObjectProp>,free:Seq<bool>,tag:Option<Label>,data:Option<(&[u8],Ty)>)->bool {
        let header=|f:ObjectProp| match tag {
            Some(Label::Named(name))=> self.spelling(f.name)==b"tag"@ && self.form(f.ty)==TyKind::Literal(name),
            Some(Label::Status(ok))=> self.spelling(f.name)==b"ok"@ && self.form(f.ty)==TyKind::BooleanLiteral(ok),
            None=>false,
        };
        let carries=|f:ObjectProp| data matches Some((k,t)) && self.spelling(f.name)==k@ && f.ty==t;
        &&& self.total_arm(fields,free)
        &&& tag.is_some() ==> exists |f| #[trigger] fields.contains(f) && header(f)
        &&& data matches Some((k,t)) ==> k@!=b"tag"@ && k@!=b"ok"@ && !self.erases(t,free) &&
            exists |f| #[trigger] fields.contains(f) && carries(f)
        &&& forall |f:ObjectProp| #[trigger] fields.contains(f) && !self.erases(f.ty,free) ==> header(f) || carries(f)
    }
}
}
