verus! {
type Fields = Seq<(String, TypeHandle)>;
pub(super) closed spec fn copied(a: Fields, b: Fields, r: TypedHandle<RecordType>, tuple: bool, v: Seq<Option<CopySlot>>, n: int) -> bool {
    let from = |i: int, j: int| (if tuple { i == j } else { a[i].0@ == b[j].0@ }) && v[j] == Some(CopySlot { types: (a[i].1, b[j].1), field: Some((r, i as usize)) });
    &&& v.len() == b.len()
    &&& forall |i: int| #![trigger a[i]] 0 <= i < n ==> exists |j: int| #![trigger b[j]] 0 <= j < b.len() && from(i, j)
    &&& forall |j: int| 0 <= j < b.len() && (#[trigger] v[j]).is_some() ==> exists |i: int| #![trigger a[i]] 0 <= i < n && from(i, j)
}
}
