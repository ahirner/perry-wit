verus! {
use crate::law::faithful;

/// Declared arrays never store dynamic values.
pub(super) open spec fn admits(declared: bool, incoming: Ty) -> bool { declared ==> incoming != Ty::DYNAMIC }
/// What the storage of an array lets a view of it, such as an instance key or an iterated element, say.
pub(super) open spec fn views(x: Storage, view: Ty) -> bool { (x.stored == Ty::DYNAMIC ==> view == Ty::DYNAMIC) && admits(x.declared, view) }
pub(super) ghost struct Storage { pub(super) stored: Ty, pub(super) declared: bool }
impl Storage {
    pub(super) open spec fn valid(self) -> bool { admits(self.declared, self.stored) }
    spec fn shares(self, other: Self) -> bool { admits(self.declared, other.stored) && admits(other.declared, self.stored) }
    /// Dynamic storage and declarations last.
    pub(super) open spec fn becomes(self, later: Self) -> bool { later.valid() && (self.stored == Ty::DYNAMIC ==> later.stored == Ty::DYNAMIC) && (self.declared ==> later.declared) }
}
/// A key names the element that the reader asked for whenever the storage lets it.
pub(super) open spec fn key(x: Storage, asked: (Ty, bool)) -> (Ty, bool) { (if !asked.1 && views(x, asked.0) { asked.0 } else { x.stored }, x.declared) }
/// The view holds for everything that the array can store later.
pub(super) open spec fn lasts(x: Storage, view: Ty) -> bool { forall |now: Storage| #[trigger] x.becomes(now) && now.declared == x.declared ==> views(now, view) }

/// An array can share storage with the instance that its key selects, whatever happened to that instance since
/// another array created it.
proof fn instances_share_storage()
    ensures faithful(|x: (Storage, (Ty, bool))| key(x.0, x.1), |x: (Storage, (Ty, bool)), first: (Storage, (Ty, bool))| x.0.valid() && first.0.valid() ==>
        forall |now: Storage| #[trigger] (Storage { stored: key(first.0, first.1).0, declared: first.0.declared }).becomes(now) ==> x.0.shares(now)),
{}

impl Alignment {
    /// A call unites its argument with the parameter unless one of them can refuse an element of the other.
    pub(super) open spec fn unites(self, a: bool, b: bool) -> bool { self is Call && admits(a, Ty::DYNAMIC) && admits(b, Ty::DYNAMIC) }
}
/// The place holds the array itself, not only a reader of it.
pub(super) open spec fn keeps(place: Placement) -> bool { !(place matches Placement::Read) }
/// Code gives the type of the place. Otherwise the arrays that it holds determine the type and can still widen it.
pub(super) open spec fn written(place: Placement) -> bool { !(place matches Placement::Entry { inferred: true }) }
/// An array filled from the view of another array can stand in for it, whatever happens to the filled array later. This
/// includes the array that a declared place describes and the one that code stores there.
proof fn views_stand_in(x: Storage, view: Ty, place: Placement, now: Storage)
    requires x.valid(), views(x, view), x.declared ==> keeps(place) && written(place), (Storage { stored: view, declared: keeps(place) && written(place) }).becomes(now),
    ensures x.shares(now),
{}
}
