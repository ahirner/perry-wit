verus! {
impl FunctionIds {
    pub(crate) closed spec fn sound(&self) -> bool { forall |id: usize| #[trigger] self.given@.contains(id) ==> id <= self.last }
    pub(crate) closed spec fn last(&self) -> u32 { self.last }
    pub(crate) closed spec fn given(&self) -> Set<usize> { self.given@ }
    /// Each id is given out once.
    pub(crate) open spec fn gives(&self, before: &Self, id: u32) -> bool { !before.given().contains(id as usize) && self.given() == before.given().insert(id as usize) }
}
}
