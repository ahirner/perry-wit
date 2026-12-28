verus! {
use vstd::iset::ISet;
broadcast use {crate::law::tail_contains, vstd::seq_lib::lemma_seq_contains_after_push};
impl View for Worklist {
    type V = ISet<Reader>;
    closed spec fn view(&self)->ISet<Reader> {
        ISet::new(|r:Reader| self.marks@.contains(r.index()))
    }
}
impl Worklist {
    pub(crate) closed spec fn fifo(self,z:Self,out:Option<Reader>)->bool {
        match out {
            Some(r) => self.pending@[0] == r && z.pending@ =~= self.pending@.skip(1),
            None => self.pending@.len() == 0,
        }
    }
    pub(crate) closed spec fn sound(self) -> bool {
        &&& self.pending@.no_duplicates()
        &&& forall |r:Reader| #[trigger] self.pending@.contains(r) <==> #[trigger] self.marks@.contains(r.index())
    }
}
}
