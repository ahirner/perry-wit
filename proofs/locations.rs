verus! {
use crate::{adapters::Idx, form::joins, joins::stores};
broadcast use crate::form::laws::lists;
impl Facts {
    pub(crate) open spec fn has(&self, loc: LocId) -> bool { loc.at() < self.values@.len() }
    pub(crate) open spec fn held(&self, loc: LocId) -> Ty { self.values@[loc.at() as int] }
    pub(crate) open spec fn changes_only(&self, before: &Self, loc: LocId) -> bool { self.values@ =~= before.values@.update(loc.at() as int, self.held(loc)) }
    /// The slot holds what it held and the new value, and names no other object.
    pub(crate) open spec fn grows(&self, before: &Self, list: Seq<Ty>, loc: LocId, value: Ty) -> bool {
        self.changes_only(before, loc) && stores(list, before.held(loc), self.held(loc)) && stores(list, value, self.held(loc)) && joins(before.held(loc), value, self.held(loc))
    }
    /// The readers of the slot run again, unless its type is the same object under another name.
    pub(crate) open spec fn tells(&self, before: &Self, types: &TypeTable, loc: LocId) -> bool {
        self.held(loc) == types.now(before.held(loc)) || self.marked@.contains(Fact::Storage(loc))
    }
}
}
