use crate::{law::{Order, least}, native::{encoded, COPY_ELEMENT, COPY_FIELD}};
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive };
impl Order for Absence {
    open spec fn le(self, b: Self) -> bool { self == b || b is Both }
    proof fn ordered(self, b: Self, c: Self) {}
}
pub open spec fn state(v: Absent) -> Absence { if v is Null { Absence::Null } else { Absence::Undefined } }
pub open spec fn holds(states: Option<Absence>, v: Absent) -> bool { Some(state(v)).le(states) }
pub open spec fn shared(declared: Option<Absence>, stored: Option<Absence>, out: Option<Absence>) -> bool {
    forall |v: Absent| #[trigger] holds(out, v) == (holds(declared, v) || holds(stored, v))
}
pub open spec fn refined(a: Absence, test: Absence, truth: bool, out: Option<Absence>) -> bool {
    forall |v: Absent| #[trigger] holds(out, v) == (holds(Some(a), v) && holds(Some(test), v) == truth)
}
}
