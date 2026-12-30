use vstd::std_specs::hash::hash_map_inv;
verus! {
broadcast use {Seq::<_>::to_set_ensures,Seq::<_>::lemma_index_contains,Seq::<_>::lemma_take_succ_push,Seq::<_>::lemma_take_any_succ,vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_take_len};
pub(crate) open spec fn needed(s:Seq<ObjectProp>,k:NameId)->bool {
    s.any(|f:ObjectProp| f.name==k && !f.optional)
}
spec fn positions(m:Map<usize,usize>,g:Seq<Declaration>,k:NameId)->Seq<usize> {
    if m.contains_key(k.at()) {g[m[k.at()] as int].rows@} else {seq![]}
}
spec fn indexed(m:Map<usize,usize>,g:Seq<Declaration>,s:Seq<ObjectProp>)->bool {
    &&& forall |j:int| 0<=j<g.len() ==> {let k=(#[trigger] g[j]).key.at(); m.contains_key(k) && m[k]==j}
    &&& forall |k:NameId| #![trigger m.contains_key(k.at())] #![trigger positions(m,g,k)] {
        let v=positions(m,g,k);
        let found=m.contains_key(k.at());
        let index=m[k.at()] as int;
        &&& found ==> index<g.len() && g[index].key==k
        &&& found == s.any(|x:ObjectProp| x.name==k)
        &&& (found && g[index].required) == needed(s,k)
        &&& v.no_duplicates()
        &&& forall |i:usize| #[trigger] v.contains(i) <==> i<s.len() && s[i as int].name==k
    }
}
impl Directory {
    spec fn represents(self,s:Seq<ObjectProp>)->bool {
        hash_map_inv(&*self.keys) && indexed((*self.keys)@,self.groups@,s)
    }
}
impl Fields {
    pub(crate) closed spec fn ready(self,t:&TypeTable)->bool {
        hash_map_inv(&self.0) && forall |p:PropertiesId| #[trigger] self.0@.contains_key(p.0) ==> self.0@[p.0].represents(t.data.props(p))
    }
}
}
