verus! {
use crate::law::total;
broadcast use {crate::law::total_update,Seq::<_>::lemma_take_len,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_index_contains};
pub(super) open spec fn subset(a:Seq<bool>,b:Seq<bool>)->bool {
    a.len()==b.len() && forall |i:int| 0<=i<a.len() && #[trigger] a[i] ==> b[i]
}
pub(super) open spec fn complement(mask:Seq<bool>,list:Seq<usize>)->bool {
    &&& list.no_duplicates()
    &&& forall |j:int| 0<=j<list.len() ==> #[trigger] list[j]<mask.len()
    &&& forall |j:usize| j<mask.len() ==> (#[trigger] list.contains(j) <==> !mask[j as int])
}
impl Dependencies {
    pub(super) closed spec fn size(self)->nat { self.users@.len() }
    pub(super) closed spec fn links(self)->nat {total(self.users@,|v:Offsets|v@.len())}
    pub(super) closed spec fn valid(self)->bool {
        let n=self.size();
        &&& n<=usize::MAX && self.allowed@.len()==n && complement(self.allowed@,self.work@)
        &&& forall |i:int,k:usize| 0<=i<n && #[trigger] self.users@[i]@.contains(k) ==> k<n
    }
    spec fn obeys(self,m:Seq<bool>,denied:spec_fn(int)->bool)->bool {
        forall |j:int,k:usize| 0<=j<self.size() && denied(j) && #[trigger] self.users@[j]@.contains(k) ==> !m[k as int]
    }
    pub(super) closed spec fn admits(self,m:Seq<bool>)->bool {
        subset(m,self.allowed@) && self.obeys(m,|j:int|!m[j])
    }
    spec fn progress(self,z:Self,i:int)->bool {
        &&& z.users==self.users && z.valid()
        &&& subset(z.allowed@,self.allowed@)
        &&& self.obeys(z.allowed@,|j:int|z.work@.take(i).contains(j as usize))
        &&& forall |m:Seq<bool>| #[trigger] self.admits(m) ==> subset(m,z.allowed@)
    }
}
}
