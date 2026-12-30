verus! {
use crate::law::{Rule,total,reachable,survives,follow,obstruction,stable};
broadcast use {crate::law::total_update,Seq::<_>::lemma_take_len,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_index_contains};
pub(super) open spec fn solves(v:Seq<bool>,r:Rule<usize>)->bool {
    forall |i:usize| #![trigger survives(r,i)] #![trigger reachable(r,i)]
        (i>=v.len() || v[i as int])==survives(r,i) && survives(r,i)==!reachable(r,i)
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
    pub(super) closed spec fn rule(self,i:usize,j:Option<usize>)->bool {
        match j {
            None=>i<self.size() && !self.allowed@[i as int],
            Some(k)=>k<self.size() && self.users@[k as int]@.contains(i),
        }
    }
    pub(super) open spec fn rules(self)->Rule<usize> { |i,j| self.rule(i,j) }
    spec fn progress(self,z:Self,i:int)->bool {
        &&& z.users==self.users && z.valid()
        &&& forall |j:int| 0<=j<self.size() && #[trigger] z.allowed@[j] ==> self.allowed@[j]
        &&& forall |x:usize| #[trigger] z.work@.contains(x) ==> reachable(self.rules(),x)
        &&& forall |x:usize,y:usize| z.work@.take(i).contains(y) && #[trigger] self.rule(x,Some(y)) ==> !z.allowed@[x as int]
    }
}
}
