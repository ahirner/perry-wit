verus! {
use crate::law::faithful;

/// Declared arrays never store dynamic values.
pub(super) open spec fn admits(declared: bool, incoming: Ty) -> bool { declared ==> incoming != Ty::DYNAMIC }
pub(super) open spec fn keyed(stored: Ty, declared: bool, key: Ty) -> bool {
    admits(declared, stored) ==> (stored == Ty::DYNAMIC ==> key == Ty::DYNAMIC) && (declared ==> key != Ty::DYNAMIC)
}
struct Storage { stored: Ty, declared: bool }
impl Storage {
    spec fn shares(self, other: Self) -> bool { admits(self.declared, other.stored) && admits(other.declared, self.stored) }
}

/// Calls that find one instance pass arrays that can share its storage.
proof fn instances_share_storage(key: spec_fn(Storage) -> Ty)
    requires forall |x: Storage| keyed(x.stored, x.declared, #[trigger] key(x)),
    ensures faithful(key, |a: Storage, b: Storage| a.shares(a) && b.shares(b) ==> a.shares(b)),
{}
}
