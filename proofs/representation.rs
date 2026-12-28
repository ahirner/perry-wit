use crate::{ObjectProp,TypeName};
verus! {
broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
pub(crate) enum Label {
    Named(TypeName),
    Status(bool),
}

impl FuncIdentity {
    pub(crate) open spec fn erased(self, free:Set<usize>) -> bool {
        self.capture_owner is None && free.contains(self.template.0 as usize)
    }
}
impl TypeTable {
    pub(crate) open spec fn encodes(&self,fields:Seq<ObjectProp>,free:Set<usize>,label:Label,payload:Option<Ty>)->bool {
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

    pub(crate) open spec fn tagged(&self,p:PropertiesId,free:Set<usize>,label:TypeName)->bool {
        let fields=self.data.props(p);
        self.total_arm(fields,free) && exists |x| #[trigger] self.case_evidence(fields,free,Some(label),x)
    }
    pub(crate) open spec fn encodable(&self,p:PropertiesId,free:Set<usize>)->bool {
        exists |label| #[trigger] self.tagged(p,free,label)
    }
    pub(crate) open spec fn distinct_tags(&self,r:Seq<PropertiesId>,free:Set<usize>)->bool {
        &&& forall |i:int| 0<=i<r.len() ==> self.encodable(#[trigger] r[i],free)
        &&& forall |i:int,j:int,l| 0<=i<j<r.len() && #[trigger] self.tagged(r[i],free,l) ==> !#[trigger] self.tagged(r[j],free,l)
    }
    pub(crate) open spec fn distinct_arms(&self,records:Seq<PropertiesId>,cases:Seq<VariantCase>,free:Set<usize>) -> bool {
        forall |i:int| 0<=i<cases.len() ==> {
            let fields=self.data.props(records[i]);
            let (label,value)=#[trigger] cases[i];
            &&& self.total_arm(fields,free)
            &&& self.case_evidence(fields,free,Some(label),value)
            &&& forall |j:int| 0<=j<i ==> (#[trigger] cases[j]).0!=label
        }
    }
    pub(crate) open spec fn required_ok(&self,props:PropertiesId) -> bool {
        exists |f:ObjectProp| #[trigger] self.data.props(props).contains(f) &&
            self.spelling(f.name)==seq![b'o',b'k'] && f.ty==Ty::BOOLEAN && !f.optional
    }
    pub(crate) open spec fn erases(&self,ty:Ty,free:Set<usize>) -> bool {
        self.form(ty) matches TyKind::Func(f) && f.erased(free)
    }
    /// A closed case has no encoding for a missing runtime field.
    pub(crate) open spec fn total_arm(&self, fields:Seq<ObjectProp>, free:Set<usize>) -> bool {
        forall |f:ObjectProp| #[trigger] fields.contains(f) && !self.erases(f.ty, free) ==> !f.optional
    }
    pub(crate) open spec fn case_evidence(&self,fields:Seq<ObjectProp>,free:Set<usize>,tag:Option<TypeName>,payload:Option<Ty>)->bool {
        &&& tag matches Some(label) ==> exists |p:ObjectProp| #[trigger] fields.contains(p) && self.spelling(p.name)==seq![b't',b'a',b'g'] && self.form(p.ty)==TyKind::Literal(label)
        &&& payload matches Some(t) ==> exists |p:ObjectProp| #[trigger] fields.contains(p) && self.spelling(p.name)==seq![b'v',b'a',b'l'] && p.ty==t
        &&& forall |p:ObjectProp| #[trigger] fields.contains(p) && !self.erases(p.ty,free) ==> (self.spelling(p.name)==seq![b't',b'a',b'g'] && self.form(p.ty) is Literal && tag.is_some()) || (self.spelling(p.name)==seq![b'v',b'a',b'l'] && payload.is_some())
    }
}
}
