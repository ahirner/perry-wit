verus! {
type Fields = Seq<(String, TypeHandle)>;
type Slots = Seq<RecordSlot>;
spec fn distinct(s: Fields) -> bool {
    forall |i:int, j:int| 0 <= i < j < s.len() ==> #[trigger] s[i].0@ != #[trigger] s[j].0@
}
spec fn maps(m: Projection, a: Fields, b: Fields, i: int, j: int) -> bool {
    if m is Tuple { i == j } else { a[i].0@ == b[j].0@ }
}
spec fn found(m: Projection, a: Fields, b: Fields, j: int, n: int) -> bool {
    exists |i:int| #![trigger a[i]] 0 <= i < n && maps(m,a,b,i,j)
}
spec fn copied(m: Projection, a: Fields, b: Fields, r: TypedHandle<RecordType>, v: Slots, n: int) -> bool {
    &&& v.len() == b.len()
    &&& forall |i:int| #![trigger a[i]] 0 <= i < n && (m is Json || m is Tuple || found(m,b,a,i,b.len() as int)) ==>
        exists |j:int| #![trigger b[j]] 0 <= j < b.len() && maps(m,a,b,i,j)
            && v[j] == RecordSlot::Copy(ProjectedField { types:(a[i].1,b[j].1), source:(r,i as usize) })
    &&& forall |j:int| 0 <= j < b.len() && (#[trigger] v[j]) is Copy ==>
        exists |i:int| #![trigger a[i]] 0 <= i < n && maps(m,a,b,i,j)
            && v[j] == RecordSlot::Copy(ProjectedField { types:(a[i].1,b[j].1), source:(r,i as usize) })
}
spec fn missing(m: Projection, s: Option<Absence>) -> Option<RecordSlot> {
    if crate::absence::holds(s, Absent::Omitted) { Some(RecordSlot::Missing(Absent::Omitted)) }
    else if m is Boundary && crate::absence::holds(s, Absent::Null) { Some(RecordSlot::Missing(Absent::Null)) }
    else { None }
}
spec fn optional(m: Projection, v: Slots, n: int, states: Seq<Option<Absence>>) -> bool {
    forall |j:int| 0 <= j < n && !(#[trigger] v[j] is Copy) ==> missing(m,states[j]) == Some(v[j])
}
pub closed spec fn matches_fields(m: Projection, a: Fields, b: Fields, r: TypedHandle<RecordType>, states: Seq<Option<Absence>>, out: Option<Vec<RecordSlot>>) -> bool {
    let n = a.len() as int;
    let width = m is Tuple && n != b.len();
    match out {
        Some(v) => !width && copied(m,a,b,r,v@,n) && optional(m,v@,b.len() as int,states),
        None => !distinct(a) || !distinct(b) || width || m is Json && (exists |i:int| #![trigger a[i]] 0 <= i < n && !found(m,b,a,i,b.len() as int))
            || exists |j:int| #![trigger states[j]] 0 <= j < b.len() && !found(m,a,b,j,n) && missing(m,states[j]) is None,
    }
}
}
