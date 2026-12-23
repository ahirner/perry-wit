verus! {
type Fields = Seq<(String, TypeHandle)>;
spec fn pairs(a: Fields, b: Fields, tuple: bool, i: int, j: int) -> bool { if tuple { i == j } else { a[i].0@ == b[j].0@ } }
pub(super) closed spec fn copied(a: Fields, b: Fields, r: TypedHandle<RecordType>, tuple: bool, v: Seq<Option<CopySlot>>, n: int) -> bool {
    let from = |i: int, j: int| pairs(a, b, tuple, i, j) && v[j] == Some(CopySlot { types: (a[i].1, b[j].1), field: Some((r, i as usize)) });
    &&& v.len() == b.len()
    &&& forall |i: int| #![trigger a[i]] 0 <= i < n ==> exists |j: int| #![trigger b[j]] 0 <= j < b.len() && from(i, j)
    &&& forall |j: int| 0 <= j < b.len() && (#[trigger] v[j]).is_some() ==> exists |i: int| #![trigger a[i]] 0 <= i < n && from(i, j)
}
pub(super) closed spec fn projected(a: Fields, b: Fields, r: TypedHandle<RecordType>, tuple: bool, out: Option<Vec<Option<CopySlot>>>) -> bool {
    match out {
        Some(v) => copied(a, b, r, tuple, v@, a.len() as int),
        None => if tuple { a.len() != b.len() } else {
            ||| exists |i: int| 0 <= i < a.len() && forall |j: int| 0 <= j < b.len() ==> #[trigger] b[j].0@ != (#[trigger] a[i]).0@
            ||| exists |i: int, j: int| 0 <= i < j < a.len() && #[trigger] a[i].0@ == #[trigger] a[j].0@
        },
    }
}
}
