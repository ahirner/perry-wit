use crate::order::{Order, least};
verus! {
partial_order!(Absence, open self <= other { self == other || other is Both });

pub open spec fn singleton(v: Absent) -> Absence {
    if v is Null { Absence::Null } else { Absence::Undefined }
}
pub open spec fn accepts(states: Option<Absence>, v: Absent) -> bool { Some(singleton(v)).le(states) }

pub open spec fn selected(a: Absence, test: Absence, truth: bool, out: Option<Absence>) -> bool {
    let keeps = |v: Absent| accepts(out, v) == (accepts(Some(a), v) && accepts(Some(test), v) == truth);
    &&& keeps(Absent::Null) && keeps(Absent::Undefined)
    &&& !truth ==> out != Some(Absence::Both)
}

pub proof fn union(a: Option<Absence>, b: Option<Absence>, r: Option<Absence>)
    requires least(a, b, r),
    ensures forall |v: Absent| #[trigger] accepts(r, v) == (accepts(a, v) || accepts(b, v)),
{
    if !accepts(a, Absent::Null) && !accepts(b, Absent::Null) { assert(a.le(Some(Absence::Undefined)) && b.le(Some(Absence::Undefined))); }
    if !accepts(a, Absent::Undefined) && !accepts(b, Absent::Undefined) { assert(a.le(Some(Absence::Null)) && b.le(Some(Absence::Null))); }
}
}
