use crate::{ObjectProp,shapes::TypeName};
verus! {
broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
impl FuncIdentity {
    pub(crate) open spec fn erased(self, free:Set<usize>) -> bool {
        self.capture_owner is None && free.contains(self.template.0 as usize)
    }
}
impl TypeTable {
    pub(crate) open spec fn erases(&self,ty:Ty,free:Set<usize>) -> bool {
        self.form(ty) matches TyKind::Func(f) && f.erased(free)
    }
    pub(crate) open spec fn case_evidence(&self,fields:Seq<ObjectProp>,free:Set<usize>,tag:Option<TypeName>,payload:Option<Ty>)->bool {
        &&& tag matches Some(label) ==> exists |p:ObjectProp| #[trigger] fields.contains(p) && self.spelling(p.name)==b"tag"@ && self.form(p.ty)==TyKind::Literal(label)
        &&& payload matches Some(t) ==> exists |p:ObjectProp| #[trigger] fields.contains(p) && self.spelling(p.name)==b"val"@ && p.ty==t
        &&& forall |p:ObjectProp| #[trigger] fields.contains(p) && !self.erases(p.ty,free) ==> (self.spelling(p.name)==b"tag"@ && self.form(p.ty) is Literal && tag.is_some()) || (self.spelling(p.name)==b"val"@ && payload.is_some())
    }
}
}
