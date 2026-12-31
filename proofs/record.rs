verus! {
type Fields = Seq<(String, TypeHandle)>;
type Slots = Seq<Option<ProjectedField>>;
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
            && v[j] == Some(ProjectedField { types:(a[i].1,b[j].1), source:(r,i as usize) })
    &&& forall |j:int| 0 <= j < b.len() && (#[trigger] v[j]).is_some() ==>
        exists |i:int| #![trigger a[i]] 0 <= i < n && maps(m,a,b,i,j)
            && v[j] == Some(ProjectedField { types:(a[i].1,b[j].1), source:(r,i as usize) })
}
#[verifier::prophetic]
pub closed spec fn stable<F: Fn(TypeHandle) -> Option<Absence>>(f: F, b: Fields) -> bool {
    forall |i:int| 0 <= i < b.len() ==> {
        let t = (#[trigger] b[i]).1;
        f.requires((t,)) && forall |x, y| #[trigger] f.ensures((t,), x) && #[trigger] f.ensures((t,), y) ==> x == y
    }
}
#[verifier::prophetic]
spec fn accepts<F: Fn(TypeHandle) -> Option<Absence>>(m: Projection, f: F, t: TypeHandle, ok: bool) -> bool {
    &&& exists |s| #[trigger] f.ensures((t,), s)
    &&& forall |s| #[trigger] f.ensures((t,), s) ==> ok == (s is Some && (m is Boundary || crate::absence::holds(s, Absent::Undefined)))
}
#[verifier::prophetic]
spec fn optional<F: Fn(TypeHandle) -> Option<Absence>>(m: Projection, v: Slots, b: Fields, n: int, f: F) -> bool {
    forall |j:int| 0 <= j < n && (#[trigger] v[j]).is_none() ==> accepts(m,f,b[j].1,true)
}
#[verifier::prophetic]
pub closed spec fn matches_fields<F: Fn(TypeHandle) -> Option<Absence>>(m: Projection, a: Fields, b: Fields, r: TypedHandle<RecordType>, absence: F, out: Option<Vec<Option<ProjectedField>>>) -> bool {
    let n = a.len() as int;
    let width = m is Tuple && n != b.len();
    match out {
        Some(v) => !width && copied(m,a,b,r,v@,n) && optional(m,v@,b,b.len() as int,absence),
        None => !distinct(a) || !distinct(b) || width || m is Json && (exists |i:int| #![trigger a[i]] 0 <= i < n && !found(m,b,a,i,b.len() as int))
            || exists |j:int| #![trigger b[j]] 0 <= j < b.len() && !found(m,a,b,j,n) && accepts(m,absence,b[j].1,false),
    }
}
}
