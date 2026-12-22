verus! {
pub(super) open spec fn covered<T>(a: Seq<(String,T)>, b: Seq<(String,T)>, tuple: bool) -> bool {
    if tuple { a.len() == b.len() } else {
        &&& forall |i: int| #![trigger a[i]] 0 <= i < a.len() ==> exists |j: int| 0 <= j < b.len() && a[i].0@ == #[trigger] b[j].0@
        &&& forall |i: int, j: int| 0 <= i < j < a.len() ==> #[trigger] a[i].0@ != #[trigger] a[j].0@
    }
}

pub(super) open spec fn projection<T: Copy, R: Copy>(a: Seq<(String,T)>, b: Seq<(String,T)>,
    record: R, tuple: bool, v: Seq<Option<Transfer<T,R>>>, n: int) -> bool {
    let edge = |i: int, j: int| (if tuple { i == j } else { a[i].0@ == b[j].0@ })
        && v[j] == Some(Slot { types: (a[i].1, b[j].1), field: Some((record, i as usize)) });
    &&& tuple ==> a.len() == b.len()
    &&& v.len() == b.len()
    &&& forall |i: int| #![trigger a[i]] 0 <= i < n ==>
        exists |j: int| #![trigger b[j]] 0 <= j < v.len() && edge(i, j)
    &&& forall |j: int, k: int| #![trigger v[j], v[k]] 0 <= j < k < v.len()
        && v[j].is_some() && v[k].is_some() ==> v[j].unwrap().field != v[k].unwrap().field
    &&& forall |j: int| 0 <= j < v.len() && (#[trigger] v[j]).is_some()
        ==> exists |i: int| #![trigger a[i]] 0 <= i < n && edge(i, j)
}
}
