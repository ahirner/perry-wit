use crate::adapters::ordered;
use crate::{domain::Values,law::Order};
verus! {
broadcast use {crate::law::inserts,Seq::<_>::to_set_ensures,Seq::<_>::lemma_push_to_set_commute,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_len};
impl TypeTable {
    pub(crate) open spec fn bound(&self,a:Ty) -> Values {
        choose |v:Values| self.form(a).describes(a,v)
    }
    spec fn admits_type(&self,a:Ty,b:Ty) -> bool {
        self.bound(a).le(self.bound(b))
    }
    spec fn accepts_atom(&self,s:Seq<Ty>,a:Ty) -> bool {
        exists |j:int| 0<=j<s.len() && self.admits_type(a,#[trigger] s[j])
    }
    pub(crate) closed spec fn includes(&self,wide:Ty,narrow:Ty)->bool {
        self.accepts(wide,self.atoms(narrow))
    }
    pub(crate) closed spec fn accepts(&self,wide:Ty,s:Seq<Ty>)->bool {
        forall |i:int| 0<=i<s.len() ==> self.accepts_atom(self.atoms(wide),#[trigger] s[i])
    }
}
impl crate::adapters::TypeData {
    pub(crate) open spec fn flatten(&self,s:Seq<Ty>) -> Set<Ty> decreases s.len() {
        if s.len()==0 { Set::empty() } else { self.flatten(s.drop_last()).union(self.atoms(s.last()).to_set()) }
    }
}
}
