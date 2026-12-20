verus! {
broadcast use { Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len, vstd::seq_lib::lemma_seq_contains_after_push };
pub(super) open spec fn order() -> Seq<u8> { seq![b'g', b'i', b's', b'u'] }
pub(super) open spec fn valid(s: Seq<u8>) -> bool {
    s.no_duplicates() && forall |i: int| 0 <= i < s.len() ==> order().contains(#[trigger] s[i])
}
impl Flags {
    pub(super) open spec fn represents(self, s: Seq<u8>) -> bool {
        &&& forall |i: int| 0 <= i < 4 ==> #[trigger] self.ordered()@[i] == (order()[i], s.contains(order()[i]))
        &&& self.global == s.contains(b'g')
        &&& self.ignore_case == s.contains(b'i')
        &&& self.dot_all == s.contains(b's')
        &&& self.unicode == s.contains(b'u')
    }
}
}
