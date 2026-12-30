use crate::ObjectProp;
verus! {
broadcast use {Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_any_succ,Seq::<_>::lemma_take_len,vstd::seq_lib::lemma_seq_contains_after_push};
type Written=Seq<(NameId,Ty)>;
impl TypeTable {
    spec fn permits(self,p:PropertiesId,w:(NameId,Ty))->bool {
        exists |f:ObjectProp| #[trigger] self.data.props(p).contains(f) && f.name==w.0 && Filter::Literal(w.1).accepts(&self,f.ty)
    }
    spec fn fits(self,t:Ty,w:Written)->bool {
        self.form(t) matches TyKind::Fixed(Aggregate::Record(p)) &&
        forall |i:int| 0<=i<w.len() ==> self.permits(p,#[trigger] w[i])
    }
    spec fn sole(self,s:Seq<Ty>,w:Written,i:int)->bool {
        0<=i<s.len() && self.fits(s[i],w) &&
        forall |j:int| 0<=j<s.len() && self.fits(#[trigger] s[j],w) ==> i==j
    }
    pub(crate) closed spec fn selects(self,t:Ty,w:Written,out:Option<PropertiesId>)->bool {
        match self.form(t) {
            TyKind::Fixed(Aggregate::Record(p))=>out==Some(p),
            TyKind::Union(a)=>{
                let s=self.members(a);
                &&& out is Some <==> exists |i:int| #[trigger] self.sole(s,w,i)
                &&& forall |i:int| #[trigger] self.sole(s,w,i) ==> self.form(s[i])==(TyKind::Fixed(Aggregate::Record(out.unwrap())))
            },
            _=>out is None,
        }
    }
}
}
