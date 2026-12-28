use crate::law::{sup,fold};
verus! {
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_len};
impl crate::adapters::TypeData {
    pub(crate) open spec fn atoms(&self,id:Ty) -> Seq<Ty> {
        if id==Ty::NEVER || id==Ty::BOTTOM { seq![] } else {
            match self.form(id) { TyKind::Union(span) => self.members(span), _=>seq![id] }
        }
    }
}
impl TypeTable {
    pub(crate) open spec fn atoms(&self,id:Ty) -> Seq<Ty> { self.data.atoms(id) }
    pub(crate) open spec fn envelope(&self,s:Seq<Ty>,x:Values) -> bool {
        sup(s, |a:Ty| self.bound(a), x)
    }
}
}
