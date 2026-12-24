verus! {
use crate::law::faithful;

/// Declared arrays never store dynamic values.
pub(super) open spec fn admits(declared: bool, incoming: Ty) -> bool { declared ==> incoming != Ty::DYNAMIC }
/// What a view of an array, such as an instance key or an iterated element, says about its storage.
pub(super) open spec fn keyed(stored: Ty, declared: bool, view: Ty) -> bool {
    admits(declared, stored) ==> (stored == Ty::DYNAMIC ==> view == Ty::DYNAMIC) && (declared ==> view != Ty::DYNAMIC)
}
pub(super) open spec fn selects(expected: Ty, stored: Ty, declared: bool, callable: bool, element: Ty) -> bool {
    element == if callable || stored == Ty::DYNAMIC || !admits(declared, expected) { stored } else { expected }
}
pub(super) open spec fn replaceable(stored: Ty, declared: bool, element: Ty) -> bool { element == if declared { stored } else { Ty::DYNAMIC } }
struct Storage { stored: Ty, declared: bool }
impl Storage {
    spec fn valid(self) -> bool { admits(self.declared, self.stored) }
    spec fn shares(self, other: Self) -> bool { admits(self.declared, other.stored) && admits(other.declared, self.stored) }
    /// Dynamic storage and declarations last.
    spec fn becomes(self, later: Self) -> bool { later.valid() && (self.stored == Ty::DYNAMIC ==> later.stored == Ty::DYNAMIC) && (self.declared ==> later.declared) }
}

/// An array can share storage with the instance that its key selects, whatever happened to that instance since
/// another array created it. Nothing else that the key depends on, such as what a reader knows about changes, matters.
proof fn instances_share_storage<C>(key: spec_fn(Storage, C) -> (Ty, bool))
    requires forall |x: Storage, c: C| keyed(x.stored, x.declared, (#[trigger] key(x, c)).0) && key(x, c).1 == x.declared,
    ensures faithful(|x: (Storage, C)| key(x.0, x.1), |x: (Storage, C), first: (Storage, C)| x.0.valid() && first.0.valid() ==>
        forall |now: Storage| #[trigger] (Storage { stored: key(first.0, first.1).0, declared: first.0.declared }).becomes(now) ==> x.0.shares(now)),
{}

/// The place holds the array itself, not only a reader of it.
pub(super) open spec fn keeps(place: Placement) -> bool { !(place matches Placement::Read) }
/// An array filled from the view of another array can stand in for it, whatever happens to the filled array later. This
/// includes the array that a declared place describes and the one that code stores there.
proof fn views_stand_in(x: Storage, view: Ty, place: Placement, now: Storage)
    requires x.valid(), keyed(x.stored, x.declared, view) || replaceable(x.stored, x.declared, view), x.declared ==> keeps(place), (Storage { stored: view, declared: keeps(place) }).becomes(now),
    ensures x.shares(now),
{}
}
