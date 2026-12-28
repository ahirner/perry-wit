verus! {
use vstd::iset::ISet;
broadcast use {vstd::seq_lib::lemma_seq_concat_contains_all_elements, Seq::<_>::to_set_ensures, Seq::<_>::lemma_index_contains, vstd::seq_lib::lemma_seq_contains_after_push};
pub open spec fn with<T>(s:Seq<T>, x:Option<T>) -> Seq<T> {
    match x { Some(i) if !s.contains(i)=>s.push(i), _=>s }
}
impl<T:Eq+Hash+Copy> View for Worklist<T> {
    type V = ISet<T>;
    closed spec fn view(&self)->ISet<T> {
        self.marks@.to_iset()
    }
}
impl<T:Eq+Hash+Copy> Worklist<T> {
    pub closed spec fn order(self) -> Seq<T> { self.pending@ }
    pub open spec fn fifo(self,z:Self,out:Option<T>)->bool {
        match out {
            Some(r) => self.order() =~= seq![r]+z.order() && self@.contains(r) && z@ =~= self@.remove(r),
            None => self.order().len()==0 && z.order().len()==0 && self@ =~= ISet::empty() && z@==self@,
        }
    }
    pub closed spec fn sound(self) -> bool {
        &&& self.pending@.no_duplicates()
        &&& self.marks@ =~= self.pending@.to_set()
    }
}
}
