use crate::{law::{Order, least}, native::{encoded, COPY_ELEMENT, COPY_FIELD}};
verus! {
broadcast use { crate::law::dominated, crate::law::reflexive, members::covered };
pub use members::*;
mod members {
    use super::*;
    impl Order for Absence {
        open spec fn le(self, b: Self) -> bool { self == b || b is Both }
        proof fn ordered(self, b: Self, c: Self) {}
    }
    pub open spec fn state(v: Absent) -> Absence { if v is Null { Absence::Null } else { Absence::Undefined } }
    pub open spec fn holds(states: Option<Absence>, v: Absent) -> bool { Some(state(v)).le(states) }
    pub broadcast proof fn covered(a: Option<Absence>, b: Option<Absence>)
        ensures #[trigger] a.le(b) == ((holds(a, Absent::Null) ==> holds(b, Absent::Null)) && (holds(a, Absent::Undefined) ==> holds(b, Absent::Undefined))),
    {}
}
/// A pattern can find no element at `position` if and only if its shortest source ends before it.
pub open spec fn missing(position: Option<usize>, length: Option<usize>, out: Option<Absence>) -> bool {
    let shortest = match length { Some(n) => n, None => 0 };
    forall |v: Absent| #[trigger] holds(out, v) == (!(v is Null) && (position matches Some(p) ==> shortest <= p))
}
pub open spec fn refined(a: Absence, test: Absence, truth: bool, out: Option<Absence>) -> bool {
    forall |v: Absent| #[trigger] holds(out, v) == (holds(Some(a), v) && holds(Some(test), v) == truth)
}
}
