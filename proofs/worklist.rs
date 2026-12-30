verus! {
use vstd::iset::ISet;
broadcast use {Seq::<_>::to_set_ensures, vstd::seq_lib::lemma_seq_contains_after_push};
impl<T> View for Worklist<T> {
    type V = ISet<T>;
    open spec fn view(&self)->ISet<T> { self.order().to_iset() }
}
impl<T> Worklist<T> {
    pub closed spec fn order(self)->Seq<T> { self.pending@ }
    pub closed spec fn sound(self) -> bool {
        self.order().no_duplicates() && self.marks@ =~= self.order().to_set()
    }
}
}
