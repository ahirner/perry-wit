verus! {
use crate::{adapters::{Contents, Idx}, form::{TyKind, joins}, joins::stores};
broadcast use crate::form::laws::lists;
impl Facts {
    pub(crate) closed spec fn has(&self, loc: LocId) -> bool { loc.at() < self.values.rows@.len() }
    pub(crate) closed spec fn held(&self, loc: LocId) -> Ty { self.values.rows@[loc.at() as int].ty }
    pub(crate) closed spec fn changes_only(&self, before: &Self, loc: LocId) -> bool { self.values.rows@ =~= before.values.rows@.update(loc.at() as int, self.values.rows@[loc.at() as int]) }
    /// The slot holds what it held and the new value, and names no other object.
    pub(crate) closed spec fn grows(&self, before: &Self, list: Seq<Ty>, loc: LocId, value: Ty) -> bool {
        self.changes_only(before, loc) && stores(list, before.held(loc), self.held(loc)) && stores(list, value, self.held(loc)) && joins(before.held(loc), value, self.held(loc))
    }
}
}
