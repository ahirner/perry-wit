use crate::adapters::ordered;
use crate::{domain::Values,law::Order};
verus! {
pub(crate) broadcast group flattening {
    Seq::<_>::lemma_map_take_succ,Seq::<_>::lemma_push_to_set_commute,Seq::<_>::to_set_ensures,
    Set::<_>::flatten_insert_union_commute,Set::<_>::lemma_flatten_contains,
}
broadcast use {flattening,crate::law::inserts,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_len};
impl TypeTable {
    pub(crate) open spec fn bound(&self,a:Ty) -> Values {
        self.form(a).denotes(a)
    }
    spec fn admits_type(&self,a:Ty,b:Ty) -> bool {
        self.bound(a).le(self.bound(b))
    }
    spec fn accepts_atom(&self,s:Seq<Ty>,a:Ty) -> bool {
        exists |j:int| 0<=j<s.len() && self.admits_type(a,#[trigger] s[j])
    }
    pub(crate) open spec fn accepts(&self,wide:Ty,s:Seq<Ty>)->bool {
        self.admits_set(wide,s.to_set())
    }
    pub(crate) closed spec fn admits_set(&self,wide:Ty,s:Set<Ty>)->bool {
        forall |a| #[trigger] s.contains(a) ==> self.accepts_atom(self.atoms(wide),a)
    }
}
impl crate::adapters::TypeData {
    pub(crate) open spec fn flatten(&self,s:Seq<Ty>) -> Set<Ty> {
        s.map_values(|t:Ty|self.atoms(t).to_set()).to_set().flatten()
    }
}
}
