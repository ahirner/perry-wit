use crate::{law::{Order, least}, native::{encoded, COPY_ELEMENT, COPY_FIELD}};
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive };
impl Order for Absence {
    open spec fn le(self, b: Self) -> bool { self == b || b is Both }
    proof fn ordered(self, b: Self, c: Self) {}
}
pub open spec fn state(v: Absent) -> Absence { if v is Null { Absence::Null } else { Absence::Undefined } }
pub open spec fn holds(states: Option<Absence>, v: Absent) -> bool { Some(state(v)).le(states) }
impl AbsenceStorage {
    pub open spec fn stores(self, own: Option<Absence>, written: Option<Absence>, now: Option<Absence>) -> bool { if self is Growing { least(own, written, now) } else { now == own } }
    pub open spec fn shareable(self, a: Option<Absence>, b: Option<Absence>) -> bool {
        self is Growing || holds(a, Absent::Null) == holds(b, Absent::Null) && holds(a, Absent::Undefined) == holds(b, Absent::Undefined)
    }
}
/// Whatever code writes through a type that objects share, the storage of each object holds afterwards.
proof fn storage_holds_shared_writes(storage: AbsenceStorage, a: Option<Absence>, b: Option<Absence>, view: Option<Absence>, v: Absent, now: Option<Absence>)
    requires storage.shareable(a, b), least(a, b, view), holds(view, v), storage.stores(a, Some(state(v)), now),
    ensures holds(now, v),
{ a.ordered(b, view); }
pub open spec fn refined(a: Absence, test: Absence, truth: bool, out: Option<Absence>) -> bool {
    forall |v: Absent| #[trigger] holds(out, v) == (holds(Some(a), v) && holds(Some(test), v) == truth)
}
}
