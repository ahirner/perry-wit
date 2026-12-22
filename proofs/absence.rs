use crate::native::{COPY_ROOT, COPY_FIELD, COPY_ELEMENT};
use crate::order::{Order, least};
verus! {
partial_order!(Absence, open self <= other { self == other || other is Both });

pub open spec fn distinct_positions() -> bool {
    COPY_ROOT != COPY_FIELD && COPY_ROOT != COPY_ELEMENT && COPY_FIELD != COPY_ELEMENT
}
pub open spec fn serialized(value: Absent, position: i32) -> Option<Absent> {
    if value is Null || position == COPY_ELEMENT { Some(Absent::Null) }
    else if position == COPY_FIELD { Some(Absent::Omitted) } else { None }
}
pub open spec fn encodable(a: Absence, p: i32, b: Option<Absence>) -> bool {
    forall |v: Absent| #[trigger] accepts(Some(a), v) ==> (serialized(v, p) matches Some(w) && accepts(b, w))
}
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
