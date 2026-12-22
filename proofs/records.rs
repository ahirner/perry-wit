use crate::fields::*;
verus! {
pub(crate) open spec fn fields<T: View>(row: Option<T>) -> Option<T::V> {
    match row { Some(s) => Some(s@), None => None }
}
pub(crate) enum Observation { Array(int), Undefined, Null, Other(int) }

pub(crate) trait RecordModel: Handles {
    spec fn spelling(&self, name: NameId) -> Seq<u8>;
    spec fn fixed(&self, ty: Ty) -> bool;
    spec fn numeric_name(&self, name: NameId) -> bool;
    spec fn text(&self, name: Self::Name) -> Seq<u8>;
    spec fn tag(&self, ty: Ty) -> Kind<Self>;
    spec fn lists(&self) -> Map<TypeListId, Seq<Ty>>;
    spec fn read(&self, object: Observation, name: NameId) -> Option<Observation>;
    spec fn valid(&self, ty: Ty) -> bool;
    spec fn fields(&self, ty: Ty) -> Option<Seq<ObjectProp>>;
    spec fn values(&self, ty: Ty) -> ISet<Observation>;
    spec fn compatible(&self, a: Ty, b: Ty, widen: bool) -> bool;
}

pub(crate) open spec fn pair<T: RecordModel>(t: &T, a: Ty, b: Ty) -> bool {
    canonical(t) && t.valid(a) && t.valid(b)
}

pub(crate) open spec fn joined<T: RecordModel>(t: &T, z: &T, a: Ty, b: Ty, r: Ty) -> bool {
    introduced(t, z, r) && included(z, a, r) && included(z, b, r)
}

pub(crate) open spec fn extends<T: RecordModel>(before: &T, after: &T) -> bool {
    &&& keeps_types(before, after)
    &&& forall |n: NameId| #[trigger] before.spelling(n) == after.spelling(n)
    &&& forall |n: NameId| #[trigger] before.numeric_name(n) == after.numeric_name(n)
}

pub(crate) open spec fn keeps_types<T: RecordModel>(before: &T, after: &T) -> bool {
    &&& canonical(before) ==> canonical(after)
    &&& forall |t: Ty| #[trigger] before.valid(t) ==> after.valid(t)
        && before.values(t) == after.values(t) && before.fields(t) == after.fields(t)
        && before.tag(t) == after.tag(t)
    &&& forall |v: Observation, n: NameId| #[trigger] before.read(v, n) == after.read(v, n)
}

pub(crate) open spec fn introduced<T: RecordModel>(a: &T, z: &T, out: Ty) -> bool {
    extends(a, z) && z.valid(out)
}

pub(crate) open spec fn well_formed<T: RecordModel>(t: &T, fields: Seq<ObjectProp>) -> bool {
    fields.all(|p: ObjectProp| t.valid(p.ty))
}

pub(crate) open spec fn located(f: Seq<ObjectProp>, hint: usize, name: NameId, found: Option<usize>) -> bool {
    if hint < f.len() && f[hint as int].name == name { found == Some(hint) }
    else {
        &&& found matches Some(i) ==> i < f.len() && f[i as int].name == name
        &&& forall |j: int| 0 <= j < f.len() && (found.is_none() || j < found.unwrap())
            ==> #[trigger] f[j].name != name
    }
}

pub(crate) open spec fn same_field(x: ObjectProp, y: ObjectProp) -> bool {
    x.name == y.name && x.optional == y.optional && x.readonly == y.readonly
}

pub(crate) open spec fn fits<T: RecordModel>(t: &T, x: ObjectProp, y: ObjectProp, mode: Pairing) -> bool {
    same_field(x, y) && t.compatible(x.ty, y.ty, !(mode is Exact))
}

pub(crate) open spec fn aligned<T: RecordModel>(
    pre: &T, t: &T, x: Seq<ObjectProp>, y: Seq<ObjectProp>,
    mode: Pairing, f: Seq<ObjectProp>, n: int, joined: int) -> bool {
    &&& f.len() == (if mode is Join { n } else { 0 }) && well_formed(t, f)
    &&& forall |i: int| #![trigger x[i]] #![trigger f[i]] 0 <= i < n ==>
        (i < joined ==> same_field(x[i], f[i]) && pre.values(x[i].ty).subset_of(t.values(f[i].ty))) &&
        exists |j: int| 0 <= j < y.len() && fits(pre, x[i], #[trigger] y[j], mode) &&
            if i < joined { pre.values(y[j].ty).subset_of(t.values(f[i].ty)) }
            else { mode is Join ==> f[i] == y[j] }
}

pub(crate) open spec fn distinct(f: Seq<ObjectProp>) -> bool {
    forall |i: int, j: int| 0 <= i < j < f.len() ==> #[trigger] f[i].name != #[trigger] f[j].name
}

pub(crate) open spec fn pairing<T: RecordModel>(
    t: &T, z: &T, a: Ty, b: Ty, mode: Pairing, out: Option<Seq<ObjectProp>>, joined: int) -> bool {
    let x = t.fields(a).unwrap();
    let y = t.fields(b).unwrap();
    let shape = t.fields(a).is_some() && t.fields(b).is_some() && x.len() == y.len();
    extends(t, z) && match out {
        None => shape && distinct(y) ==> !(forall |i: int| 0 <= i < x.len() ==>
            exists |j: int| 0 <= j < y.len() && fits(t, #[trigger] x[i], #[trigger] y[j], mode)),
        Some(f) => shape && t.valid(a) && t.valid(b) && well_formed(t, x) && well_formed(t, y)
            && 0 <= joined <= x.len() && aligned(t, z, x, y, mode, f, x.len() as int, joined),
    }
}

pub(crate) open spec fn record_bound<T: RecordModel>(t: &T, z: &T, a: Ty, b: Ty, out: Option<Ty>) -> bool {
    match out {
        None => pairing(t, z, a, b, Pairing::Join, None, 0),
        Some(c) => {
            &&& z.fields(c) matches Some(f) && pairing(t, z, a, b, Pairing::Join, Some(f), f.len() as int)
            &&& joined(t, z, a, b, c)
        }
    }
}

// Declaration order is irrelevant to the observations of a named projection.
spec fn projects<T: RecordModel>(t: &T, r: Ty, n: NameId, v: Observation) -> bool {
    let f = t.fields(r).unwrap();
    t.fields(r).is_some() && exists |i: int| 0 <= i < f.len()
        && #[trigger] f[i].name == n && t.values(f[i].ty).contains(v)
}

proof fn projection<T: RecordModel>(pre: &T, t: &T, a: Ty, b: Ty, c: Ty, n: NameId, v: Observation)
    requires record_bound(pre, t, a, b, Some(c)), distinct(pre.fields(a).unwrap()),
    ensures pre.fields(a).is_some(), pre.fields(b).is_some(),
        projects(pre, a, n, v) || projects(pre, b, n, v) ==> projects(t, c, n, v),
{
    let x = pre.fields(a).unwrap();
    let y = pre.fields(b).unwrap();
    let f = t.fields(c).unwrap();
    let indices = Set::<int>::range(0, x.len() as int);
    let at = |i: int| choose |j: int| 0 <= j < y.len() && fits(pre, x[i], #[trigger] y[j], Pairing::Join)
        && pre.values(y[j].ty).subset_of(t.values(f[i].ty));
    assert forall |i: int| #![trigger x[i].name] #![trigger at(i)] indices.contains(i) implies
        indices.contains(at(i)) && same_field(x[i], y[at(i)]) &&
        (x[i].name == n && (pre.values(x[i].ty).contains(v) || pre.values(y[at(i)].ty).contains(v))
            ==> projects(t, c, n, v)) by {}
    vstd::set_lib::lemma_map_size(indices, indices.map(at), at);
    vstd::set_lib::lemma_subset_equality(indices.map(at), indices);
    if projects(pre, b, n, v) {
        let j = choose |j: int| 0 <= j < y.len() && #[trigger] y[j].name == n && pre.values(y[j].ty).contains(v);
        indices.lemma_map_contains(at, j);
    }
}
}
