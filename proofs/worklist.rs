verus! {
use vstd::iset::ISet;
broadcast use {crate::law::tail_contains, vstd::seq_lib::lemma_seq_contains_after_push};
pub open spec fn with<T>(s:Seq<T>, x:Option<T>) -> Seq<T> {
    match x { Some(i) if !s.contains(i)=>s.push(i), _=>s }
}
impl<T:Eq+Hash+Copy> View for Worklist<T> {
    type V = ISet<T>;
    closed spec fn view(&self)->ISet<T> {
        ISet::new(|r:T| self.marks@.contains(r))
    }
}
impl<T:Eq+Hash+Copy> Worklist<T> {
    pub closed spec fn order(self) -> Seq<T> { self.pending@ }
    pub open spec fn fifo(self,z:Self,out:Option<T>)->bool {
        match out {
            Some(r) => self.order() =~= seq![r]+z.order(),
            None => self.order().len() == 0 && z.order().len()==0,
        }
    }
    pub closed spec fn sound(self) -> bool {
        &&& self.pending@.no_duplicates()
        &&& forall |r:T| #[trigger] self.pending@.contains(r) <==> #[trigger] self.marks@.contains(r)
    }
}
}
