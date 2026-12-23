verus! {
pub(super) open spec fn located(f: Seq<ObjectProp>, name: NameId, found: Option<usize>) -> bool {
    match found { Some(i) => i < f.len() && f[i as int].name == name, None => forall |j: int| 0 <= j < f.len() ==> #[trigger] f[j].name != name }
}
pub(super) open spec fn alike(x: ObjectProp, y: ObjectProp) -> bool { x.name == y.name && x.optional == y.optional && x.readonly == y.readonly }
pub(super) open spec fn fits(t: &TypeTable, x: ObjectProp, y: ObjectProp, mode: Pairing) -> bool { alike(x, y) && t.pairs(x.ty, y.ty, !(mode is Exact)) }
pub(super) open spec fn distinct(f: Seq<ObjectProp>) -> bool { forall |i: int, j: int| 0 <= i < j < f.len() ==> #[trigger] f[i].name != #[trigger] f[j].name }
pub(super) open spec fn matched(t: &TypeTable, x: Seq<ObjectProp>, y: Seq<ObjectProp>, mode: Pairing, f: Seq<ObjectProp>, n: int) -> bool {
    &&& f.len() == if mode is Join { n } else { 0 }
    &&& forall |i: int| #![trigger x[i]] 0 <= i < n ==> exists |j: int| 0 <= j < y.len() && fits(t, x[i], #[trigger] y[j], mode) && (mode is Join ==> f[i] == y[j])
}
pub(super) open spec fn paired(t: &TypeTable, a: Ty, b: Ty, mode: Pairing, out: Option<Vec<ObjectProp>>) -> bool {
    let (x, y) = (t.fields(a).unwrap(), t.fields(b).unwrap());
    let shaped = t.fields(a).is_some() && t.fields(b).is_some() && x.len() == y.len();
    match out {
        Some(f) => shaped && matched(t, x, y, mode, f@, x.len() as int),
        None => shaped && distinct(y) ==> exists |i: int| #![trigger x[i]] 0 <= i < x.len() && forall |j: int| 0 <= j < y.len() ==> !fits(t, x[i], #[trigger] y[j], mode),
    }
}
pub(super) open spec fn joining(t: &TypeTable, z: &TypeTable, a: Ty, b: Ty, f: Seq<ObjectProp>, n: int) -> bool {
    let (x, y) = (t.fields(a).unwrap(), t.fields(b).unwrap());
    &&& t.grows(z) && t.fields(a).is_some() && t.fields(b).is_some() && f.len() == x.len() == y.len() && n <= f.len()
    &&& forall |i: int| #![trigger x[i]] #![trigger f[i]] 0 <= i < f.len() ==> alike(x[i], f[i]) && exists |j: int| 0 <= j < y.len()
        && fits(t, x[i], #[trigger] y[j], Pairing::Join) && if i < n { z.joins(x[i].ty, y[j].ty, f[i].ty) } else { f[i] == y[j] }
}
pub(super) open spec fn joined(t: &TypeTable, z: &TypeTable, a: Ty, b: Ty, out: Option<Ty>) -> bool {
    match out {
        Some(c) => z.fields(c) matches Some(f) && joining(t, z, a, b, f, f.len() as int),
        None => paired(t, a, b, Pairing::Join, None),
    }
}
}
