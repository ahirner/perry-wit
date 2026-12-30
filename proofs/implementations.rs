verus! {
pub use vstd::std_specs::btree::{btree_map_inv, btree_set_inv};

mod implementing {
use super::*;
impl Implementations {
    pub(crate) open(super) spec fn runs(self, f: u32) -> u32 { if self.0@.contains_key(f) { self.0@[f] } else { f } }
    pub(crate) open(super) spec fn sound(self) -> bool {
        btree_map_inv(&self.0) && forall |f: u32| #[trigger] self.0@.contains_key(f) ==> self.0@.contains_key(self.0@[f]) && self.0@[self.0@[f]] == self.0@[f]
    }
    pub(crate) open(super) spec fn allows(self, f: u32, variant: u32) -> bool { self.0@.contains_key(f) ==> self.0@[f] == variant }
    pub(crate) open(super) spec fn selected(self, z: Self, generic: u32, variant: u32, out: bool) -> bool {
        &&& out == (self.allows(generic, variant) && self.allows(variant, variant))
        &&& forall |f: u32| #[trigger] z.runs(f) == if out && f == generic { variant } else { self.runs(f) }
    }
    /// The functions run themselves, so two calls that run the same function link one.
    pub(crate) open(super) spec fn implements(self, functions: Set<u32>) -> bool { forall |f: u32| #[trigger] functions.contains(f) ==> self.runs(f) == f }
    pub(crate) open(super) spec fn visited(self, linked: Set<u32>, a: Set<u32>, z: Set<u32>, call: u32, out: Option<u32>) -> bool {
        &&& self.implements(z) && (linked.contains(self.runs(call)) || z.contains(self.runs(call)))
        &&& match out { Some(f) => !linked.contains(f) && !a.contains(f) && z == a.insert(f), None => z == a }
    }
}
}
}
