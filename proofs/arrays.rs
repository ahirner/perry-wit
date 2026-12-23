verus! {
use crate::law::faithful;

/// Declared arrays never store dynamic values.
pub(super) open spec fn admits(declared: bool, incoming: Ty) -> bool { declared ==> incoming != Ty::DYNAMIC }
/// What a view of an array, such as an instance key or an iterated element, says about its storage.
pub(super) open spec fn keyed(stored: Ty, declared: bool, view: Ty) -> bool {
    admits(declared, stored) ==> (stored == Ty::DYNAMIC ==> view == Ty::DYNAMIC) && (declared ==> view != Ty::DYNAMIC)
}
struct Storage { stored: Ty, declared: bool }
impl Storage {
    spec fn shares(self, other: Self) -> bool { admits(self.declared, other.stored) && admits(other.declared, self.stored) }
}

/// Arrays with one view can share storage, and so can an array and one filled from its view.
/// Nothing else that the view depends on, such as what a reader knows about changes, matters.
proof fn views_share_storage<C>(view: spec_fn(Storage, C) -> Ty)
    requires forall |x: Storage, c: C| keyed(x.stored, x.declared, #[trigger] view(x, c)),
    ensures
        faithful(|x: (Storage, C)| view(x.0, x.1), |a: (Storage, C), b: (Storage, C)| a.0.shares(a.0) && b.0.shares(b.0) ==> a.0.shares(b.0)),
        forall |x: Storage, c: C| x.shares(x) ==> x.shares(Storage { stored: #[trigger] view(x, c), declared: false }),
{}
}
