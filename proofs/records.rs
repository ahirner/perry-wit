use crate::coverage::bijection;
use crate::lattice::*;
verus! {
pub(crate) enum Observation { Array(int), Undefined, Null, Other(int) }

pub(crate) trait RecordModel: Handles + crate::property::NameModel {
    spec fn tag(&self, ty: Ty) -> Kind<Self>;
    spec fn read(&self, object: Observation, name: NameId) -> Option<Observation>;
    spec fn valid(&self, ty: Ty) -> bool;
    spec fn fields(&self, ty: Ty) -> Option<Seq<ObjectProp>>;
    spec fn values(&self, ty: Ty) -> ISet<Observation>;
    spec fn compatible(&self, a: Ty, b: Ty, widen: bool) -> bool;
}

pub(crate) open spec fn fields_of<T: RecordModel>(t: &T, a: Ty, out: Option<&[ObjectProp]>) -> bool {
    match out {
        Some(f) => t.fields(a) == Some(f@) && well_formed(t, f@),
        None => t.fields(a).is_none(),
    }
}

pub(crate) open spec fn pair<T: RecordModel>(t: &T, a: Ty, b: Ty) -> bool {
    super::lattice::canonical(t) && t.valid(a) && t.valid(b)
}

pub(crate) open spec fn joined<T: RecordModel>(t: &T, z: &T, a: Ty, b: Ty, r: Ty) -> bool {
    extends(t, z) && z.valid(r) && covers_both(z, a, b, r)
}

pub(crate) open spec fn covers_both<T: RecordModel>(t: &T, a: Ty, b: Ty, c: Ty) -> bool {
    t.values(a).union(t.values(b)).subset_of(t.values(c))
}

pub(crate) open spec fn extends<T: RecordModel>(before: &T, after: &T) -> bool {
    &&& keeps_types(before, after)
    &&& forall |n: NameId| #[trigger] before.spelling(n) == after.spelling(n)
    &&& forall |n: NameId| #[trigger] before.numeric_name(n) == after.numeric_name(n)
}

pub(crate) open spec fn keeps_types<T: RecordModel>(before: &T, after: &T) -> bool {
    &&& super::lattice::canonical(before) ==> super::lattice::canonical(after)
    &&& forall |t: Ty| #[trigger] before.valid(t) ==> after.valid(t)
        && before.values(t) == after.values(t) && before.fields(t) == after.fields(t)
        && before.tag(t) == after.tag(t)
    &&& forall |v: Observation, n: NameId| #[trigger] before.read(v, n) == after.read(v, n)
}

pub(crate) open spec fn well_formed<T: RecordModel>(t: &T, fields: Seq<ObjectProp>) -> bool {
    forall |i: int| 0 <= i < fields.len() ==> t.valid(#[trigger] fields[i].ty)
}

#[verifier::prophetic]
pub(crate) open spec fn located<F: Fn(NameId) -> bool>(f: Seq<ObjectProp>, matches: F, found: Option<usize>) -> bool {
    match found {
        Some(i) => i < f.len() && matches.ensures((f[i as int].name, ), true),
        None => forall |i: int| 0 <= i < f.len() ==> matches.ensures((#[trigger] f[i].name, ), false),
    }
}

pub(crate) open spec fn valid_pair<T: RecordModel>(
    t: &T, a: Ty, b: Ty, x: Seq<ObjectProp>, y: Seq<ObjectProp>) -> bool {
    t.valid(a) && t.valid(b) && t.fields(a) == Some(x) && t.fields(b) == Some(y)
    && x.len() == y.len() && well_formed(t, x) && well_formed(t, y)
}

pub(crate) open spec fn same_field(x: ObjectProp, y: ObjectProp) -> bool {
    x.name == y.name && x.optional == y.optional && x.readonly == y.readonly
}

pub(crate) open spec fn fits<T: RecordModel>(t: &T, x: ObjectProp, y: ObjectProp, mode: Pairing) -> bool {
    same_field(x, y) && t.compatible(x.ty, y.ty, mode != Pairing::Exact)
}

pub(crate) open spec fn aligned<T: RecordModel>(
    t: &T, x: Seq<ObjectProp>, y: Seq<ObjectProp>, mode: Pairing, f: Seq<ObjectProp>, n: int) -> bool {
    &&& f.len() == (if mode == Pairing::Join { n } else { 0 })
    &&& well_formed(t, f)
    &&& forall |i: int| 0 <= i < f.len() ==> same_field(x[i], #[trigger] f[i])
    &&& forall |i: int| 0 <= i < n ==> exists |j: int| 0 <= j < y.len() &&
        fits(t, #[trigger] x[i], #[trigger] y[j], mode) && (mode == Pairing::Join ==> f[i] == y[j])
}

pub(crate) open spec fn eligible<T: RecordModel>(t: &T, a: Ty, b: Ty, mode: Pairing) -> bool {
    let x = t.fields(a).unwrap();
    let y = t.fields(b).unwrap();
    &&& t.fields(a).is_some() && t.fields(b).is_some() && x.len() == y.len()
    &&& forall |i: int| 0 <= i < x.len() ==>
        exists |j: int| 0 <= j < y.len() && fits(t, #[trigger] x[i], #[trigger] y[j], mode)
}

pub(crate) open spec fn distinct(f: Seq<ObjectProp>) -> bool {
    forall |i: int, j: int| 0 <= i < j < f.len() ==> #[trigger] f[i].name != #[trigger] f[j].name
}

pub(crate) open spec fn paired<T: RecordModel>(
    t: &T, a: Ty, b: Ty, mode: Pairing, out: Option<Vec<ObjectProp>>) -> bool {
    let x = t.fields(a).unwrap();
    let y = t.fields(b).unwrap();
    match out {
        None => distinct(y) ==> !eligible(t, a, b, mode),
        Some(f) => valid_pair(t, a, b, x, y) && aligned(t, x, y, mode, f@, x.len() as int),
    }
}

pub(crate) open spec fn merging<T: RecordModel>(pre: &T, t: &T, a: Ty, b: Ty, f: Seq<ObjectProp>, n: int) -> bool {
    let x = pre.fields(a).unwrap();
    let y = pre.fields(b).unwrap();
    &&& valid_pair(pre, a, b, x, y)
    &&& 0 <= n <= x.len() && f.len() == x.len()
    &&& well_formed(t, f)
    &&& forall |i: int| 0 <= i < f.len() ==> same_field(x[i], #[trigger] f[i]) &&
        (i < n ==> pre.values(x[i].ty).subset_of(t.values(f[i].ty))) &&
        exists |j: int| 0 <= j < y.len() && same_field(x[i], #[trigger] y[j]) &&
            if i < n { pre.values(y[j].ty).subset_of(t.values(f[i].ty)) }
            else { f[i] == y[j] }
}

#[verifier::inline]
pub(crate) open spec fn record_bound<T: RecordModel>(pre: &T, t: &T, a: Ty, b: Ty, out: Option<Ty>) -> bool {
    match out {
        None => distinct(pre.fields(b).unwrap()) ==> !eligible(pre, a, b, Pairing::Join),
        Some(c) => {
            let f = t.fields(c).unwrap();
            t.valid(c) && t.fields(c).is_some() && merging(pre, t, a, b, f, f.len() as int)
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
        pre.fields(a).is_some(),
    ensures pre.fields(b).is_some(),
        pre.fields(b).is_some() && (projects(pre, a, n, v) || projects(pre, b, n, v)) ==> projects(t, c, n, v),
{
    let x = pre.fields(a).unwrap();
    let y = pre.fields(b).unwrap();
    let f = t.fields(c).unwrap();
    let names = Seq::new(x.len(), |i: int| x[i].name);
    let more = Seq::new(y.len(), |i: int| y[i].name);
    assert forall |i: int| 0 <= i < names.len() implies more.contains(#[trigger] names[i]) by {
        let j = choose |j: int| 0 <= j < y.len() && same_field(x[i], #[trigger] y[j]) &&
            pre.values(y[j].ty).subset_of(t.values(f[i].ty));
        assert(more[j] == names[i]);
    }
    names.unique_seq_to_set();
    bijection(names.to_set(), more);
    if projects(pre, a, n, v) {
        let i = choose |i: int| 0 <= i < x.len() && #[trigger] x[i].name == n && pre.values(x[i].ty).contains(v);
        assert(t.values(f[i].ty).contains(v));
    } else if projects(pre, b, n, v) {
        let j = choose |j: int| 0 <= j < y.len() && #[trigger] y[j].name == n && pre.values(y[j].ty).contains(v);
        assert(more[j] == n);
        assert(names.to_set().contains(n));
        let i = names.index_of(n);
        let k = choose |k: int| 0 <= k < y.len() && same_field(x[i], #[trigger] y[k]) &&
            pre.values(y[k].ty).subset_of(t.values(f[i].ty));
        assert(more[j] == more[k]);
    }
}

pub(crate) proof fn lift_fields<T: RecordModel>(pre: &T, t: &T, a: Ty, b: Ty, c: Ty)
    requires super::lattice::canonical(pre), extends(pre, t), pre.valid(a), pre.valid(b),
        record_bound(pre, t, a, b, Some(c)),
    ensures covers_both(t, a, b, c),
{
    assert(pre.fields(a).is_some() && pre.fields(b).is_some());
}
}
