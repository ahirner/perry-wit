verus! {
use crate::law::{faithful, projected};
pub use vstd::std_specs::btree::{btree_map_inv, btree_set_inv};
broadcast use { vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp, vstd::laws_eq::group_laws_eq };

mod implementing {
use super::*;
impl Implementations {
    pub(crate) open(super) spec fn runs(self, f: u32) -> u32 { if self.0@.contains_key(f) { self.0@[f] } else { f } }
    pub(crate) open(super) spec fn sound(self) -> bool {
        btree_map_inv(&self.0) && forall |f: u32| #[trigger] self.0@.contains_key(f) ==> self.0@.contains_key(self.0@[f]) && self.0@[self.0@[f]] == self.0@[f]
    }
    pub(crate) open(super) spec fn assigned(self, z: Self, f: u32, implementation: u32, out: bool) -> bool {
        &&& btree_map_inv(&z.0) && z.0@ == self.0@.insert(f, implementation)
        &&& out == (self.0@.contains_key(f) ==> self.0@[f] == implementation)
    }
    pub(crate) open(super) spec fn admits(self, f: u32, variant: u32) -> bool { self.0@.contains_key(f) ==> self.0@[f] == variant }
    pub(crate) open(super) spec fn selected(self, z: Self, generic: u32, variant: u32, out: bool) -> bool {
        &&& out == (self.admits(generic, variant) && self.admits(variant, variant))
        &&& forall |f: u32| #[trigger] z.runs(f) == if out && f == generic { variant } else { self.runs(f) }
    }
    pub(crate) open(super) spec fn implements(self, functions: Set<u32>) -> bool { projected(functions, |f: u32| self.runs(f)) }
    pub(crate) open(super) spec fn shares(self, a: Set<u32>, b: Set<u32>) -> bool { faithful(|f: u32| self.runs(f), |f: u32, g: u32| a.contains(f) && b.contains(g) ==> f == g) }
    pub(crate) open(super) spec fn visited(self, linked: Set<u32>, a: Set<u32>, z: Set<u32>, call: u32, out: Option<u32>) -> bool {
        &&& self.implements(z) && self.shares(linked, z) && self.shares(z, z)
        &&& (linked.contains(self.runs(call)) || z.contains(self.runs(call)))
        &&& match out { Some(f) => !linked.contains(f) && !a.contains(f) && z == a.insert(f), None => z == a }
    }
}
}
}
