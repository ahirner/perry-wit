use crate::{law::Order, native::encoded};
verus! {
pub use members::*;
mod members {
    use super::*;
    impl Order for Absence {
        open spec fn le(self, b: Self) -> bool { self == b || b is Both }
        proof fn ordered(self, b: Self, c: Self) {}
    }
    pub open spec fn state(v: Absent) -> Absence { if v is Null { Absence::Null } else { Absence::Undefined } }
    pub open spec fn holds(states: Option<Absence>, v: Absent) -> bool { Some(state(v)).le(states) }
}
}
