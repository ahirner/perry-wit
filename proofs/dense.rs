verus! {
impl LocationSpan {
    pub(crate) closed spec fn address(self, slot: u32) -> Option<LocId> {
        if self.start + slot < self.end { Some(LocId((self.start + slot) as u32)) } else { None }
    }
    pub(crate) closed spec fn fresh(self, base: nat, count: nat) -> bool {
        forall |i: u32| #[trigger] self.address(i) == if i < count { Some(LocId((base + i) as u32)) } else { None }
    }
}
impl<I, T> View for IdxVec<I, T> { type V = Seq<T>; closed spec fn view(&self) -> Seq<T> { self.data@ } }
impl<I: Idx, T> vstd::std_specs::core::IndexSpecImpl<I> for IdxVec<I, T> { open(crate) spec fn index_req(&self, i: &I) -> bool { i.at() < self@.len() } }
#[verifier::prophetic]
pub(crate) open spec fn filled<T, F: Fn() -> T>(a: Seq<T>, i: int, x: T, init: F) -> bool {
    if i < a.len() { x == a[i] } else { init.ensures((), x) }
}
#[verifier::prophetic]
pub(crate) open spec fn extended<T, F: Fn() -> T>(a: Seq<T>, b: Seq<T>, init: F, except: int) -> bool {
    a.len() <= b.len() && forall |i: int| 0 <= i < b.len() && i != except ==> filled(a, i, #[trigger] b[i], init)
}
}
