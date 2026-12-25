use crate::{adapters::{Kind, form, layout, props}, form::{distinct, joins, names, within, laws::{fieldwise, placed}}};
verus! {
broadcast use { crate::adapters::sound, laws::joined_types, laws::boxed, laws::put, laws::added, laws::kept, laws::stays, laws::grown };
use laws::{boxes, fields, record, grows, joined, joining, matched, one, paired, pairs, reads, shares_layout, stored};
pub(super) open spec fn located(f: Seq<ObjectProp>, name: NameId, found: Option<usize>) -> bool {
    match found { Some(i) => i < f.len() && f[i as int].name == name, None => forall |j: int| 0 <= j < f.len() ==> #[trigger] f[j].name != name }
}
pub(crate) mod laws {
use super::*;
use crate::form::laws::widens;
pub(crate) open spec fn stored(f: Seq<ObjectProp>, slots: Seq<ObjectProp>) -> bool { forall |i: int| 0 <= i < f.len() ==> placed(#[trigger] f[i], slots) }
pub(crate) open spec fn grows(a: Seq<ObjectProp>, b: Seq<ObjectProp>) -> bool {
    a.len() <= b.len() && forall |k: int| #![trigger a[k]] #![trigger b[k]] 0 <= k < a.len() ==> a[k].name == b[k].name && (a[k].optional ==> b[k].optional) && within(a[k].ty, b[k].ty)
}
/// A record reads a boxed slot as a boxed value.
pub(crate) open spec fn reads(f: Seq<ObjectProp>, slots: Seq<ObjectProp>) -> bool {
    forall |i: int, k: int| 0 <= i < f.len() && 0 <= k < slots.len() && (#[trigger] f[i]).name == (#[trigger] slots[k]).name && slots[k].ty == Ty::DYNAMIC ==> f[i].ty == Ty::DYNAMIC
}
/// The first fields of a record, each with the type of its slot if the slot is boxed.
pub(crate) open spec fn boxes(a: Seq<ObjectProp>, slots: Seq<ObjectProp>, b: Seq<ObjectProp>) -> bool {
    &&& b.len() <= a.len() && reads(b, slots)
    &&& forall |i: int| #![trigger b[i]] 0 <= i < b.len() ==> b[i] == a[i] || b[i] == (ObjectProp { ty: Ty::DYNAMIC, ..a[i] })
}
pub(crate) broadcast proof fn boxed(a: Seq<ObjectProp>, slots: Seq<ObjectProp>, b: Seq<ObjectProp>)
    requires #[trigger] boxes(a, slots, b), a.len() == b.len(),
    ensures fieldwise(a, b),
{
    broadcast use { crate::form::laws::constants, crate::form::laws::alone };
    assert(labels(a) =~= labels(b)) by { assert forall |i: int| 0 <= i < a.len() implies labels(a)[i] == #[trigger] labels(b)[i] by { assert(b[i].name == a[i].name); } }
    assert forall |i: int| 0 <= i < a.len() implies placed(#[trigger] a[i], b) by { assert(b[i].name == a[i].name); }
}
pub(crate) broadcast proof fn put(p: ObjectProp, a: Seq<ObjectProp>, k: int, q: ObjectProp)
    requires 0 <= k < a.len(), p.name == q.name, p.optional ==> q.optional, within(p.ty, q.ty),
    ensures #[trigger] placed(p, a.update(k, q)),
{ assert(a.update(k, q)[k] == q); }
pub(crate) broadcast proof fn added(p: ObjectProp, a: Seq<ObjectProp>, q: ObjectProp)
    requires p.name == q.name, p.optional ==> q.optional, within(p.ty, q.ty),
    ensures #[trigger] placed(p, a.push(q)),
{ assert(a.push(q)[a.len() as int] == q); }
pub(crate) broadcast proof fn kept(p: ObjectProp, a: Seq<ObjectProp>, b: Seq<ObjectProp>)
    requires #[trigger] grows(a, b), #[trigger] placed(p, a),
    ensures placed(p, b),
{
    let k = choose |k: int| 0 <= k < a.len() && p.name == (#[trigger] a[k]).name && (p.optional ==> a[k].optional) && within(p.ty, a[k].ty);
    assert(b[k].name == p.name);
}
pub(crate) broadcast proof fn stays(f: Seq<ObjectProp>, a: Seq<ObjectProp>, b: Seq<ObjectProp>)
    requires #[trigger] grows(a, b), #[trigger] stored(f, a),
    ensures stored(f, b),
{ broadcast use kept; }
pub(crate) broadcast proof fn grown(a: Seq<ObjectProp>, b: Seq<ObjectProp>, c: Seq<ObjectProp>)
    requires #[trigger] grows(a, b), #[trigger] grows(b, c),
    ensures grows(a, c),
{ assert forall |k: int| 0 <= k < a.len() implies #[trigger] a[k].name == c[k].name && (a[k].optional ==> c[k].optional) && within(a[k].ty, c[k].ty) by { assert(b[k].name == a[k].name); } }
pub(crate) open spec fn record(ty: Ty) -> Option<PropertiesId> { match form::<TyKind>(ty) { TyKind::Object { props, index: None } => Some(props), _ => None } }
pub(crate) open spec fn fields(ty: Ty) -> Option<Seq<ObjectProp>> { match record(ty) { Some(p) => Some(props(p)), None => None } }
pub(crate) open spec fn shares_layout(a: Ty, b: Ty) -> bool { layout(a).is_some() && layout(a) == layout(b) }
pub(crate) open spec fn one(a: Ty, b: Ty, mode: Pairing) -> bool { mode == (Pairing::Join { one: true }) || layout(a).is_some() && layout(a) == layout(b) }
pub(crate) open spec fn pairs(t: &TypeTable, x: ObjectProp, y: ObjectProp, mode: Pairing, one: bool) -> bool {
    x.name == y.name && (one || x.optional == y.optional && x.readonly == y.readonly && t.pairs(x.ty, y.ty, !(mode is Exact)))
}
/// The field `f` can be absent if one of the others can, and code writes it if it writes one of them.
pub(crate) open spec fn covers(x: ObjectProp, y: ObjectProp, f: ObjectProp) -> bool { x.name == y.name && f.name == x.name && f.optional == (x.optional || y.optional) && f.readonly == (x.readonly && y.readonly) }
pub(crate) open spec fn matched(t: &TypeTable, x: Seq<ObjectProp>, y: Seq<ObjectProp>, mode: Pairing, one: bool, f: Seq<ObjectProp>, n: int) -> bool {
    &&& f.len() == if mode is Join { n } else { 0 }
    &&& forall |i: int| #![trigger x[i]] 0 <= i < n ==> exists |j: int| 0 <= j < y.len() && pairs(t, x[i], #[trigger] y[j], mode, one) && (mode is Join ==> covers(x[i], y[j], f[i]) && f[i].ty == y[j].ty)
}
pub(crate) open spec fn paired(t: &TypeTable, a: Ty, b: Ty, mode: Pairing, out: Option<Vec<ObjectProp>>) -> bool {
    let (x, y) = (fields(a).unwrap(), fields(b).unwrap());
    let shaped = fields(a).is_some() && fields(b).is_some() && x.len() == y.len() && (mode is Widen || layout(a) == layout(b));
    match out {
        Some(f) => shaped && matched(t, x, y, mode, one(a, b, mode), f@, x.len() as int),
        None => shaped && distinct(y) ==> exists |i: int| #![trigger x[i]] 0 <= i < x.len() && forall |j: int| 0 <= j < y.len() ==> !pairs(t, x[i], #[trigger] y[j], mode, one(a, b, mode)),
    }
}
pub(crate) open spec fn joining(t: &TypeTable, a: Ty, b: Ty, mode: Pairing, f: Seq<ObjectProp>, n: int) -> bool {
    let (x, y) = (fields(a).unwrap(), fields(b).unwrap());
    &&& fields(a).is_some() && fields(b).is_some() && f.len() == x.len() == y.len() && n <= f.len()
    &&& forall |i: int| #![trigger x[i]] #![trigger f[i]] 0 <= i < f.len() ==> f[i].name == x[i].name && exists |j: int| 0 <= j < y.len() && pairs(t, x[i], #[trigger] y[j], mode, one(a, b, mode))
        && covers(x[i], y[j], f[i]) && if i < n { joins(x[i].ty, y[j].ty, f[i].ty) } else { f[i].ty == y[j].ty }
}
pub(crate) open spec fn joined(t: &TypeTable, a: Ty, b: Ty, mode: Pairing, out: Option<Ty>) -> bool {
    match out {
        Some(c) => fields(c) matches Some(f) && joining(t, a, b, mode, f, f.len() as int),
        None => paired(t, a, b, mode, None),
    }
}
spec fn labels(x: Seq<ObjectProp>) -> Seq<NameId> { x.map_values(|f: ObjectProp| f.name) }
proof fn label(x: Seq<ObjectProp>, n: NameId) requires names(x).contains(n), ensures exists |i: int| 0 <= i < x.len() && (#[trigger] x[i]).name == n
{ let i = choose |i: int| 0 <= i < labels(x).len() && labels(x)[i] == n; assert(x[i].name == n); }
proof fn same_names(x: Seq<ObjectProp>, y: Seq<ObjectProp>)
    requires distinct(x), x.len() == y.len(), forall |i: int| 0 <= i < x.len() ==> names(y).contains((#[trigger] x[i]).name),
    ensures names(x) == names(y),
{
    labels(x).unique_seq_to_set(); labels(y).lemma_cardinality_of_set();
    assert forall |n: NameId| names(x).contains(n) implies names(y).contains(n) by { label(x, n); }
    vstd::set_lib::lemma_len_subset(names(x), names(y));
    vstd::set_lib::lemma_subset_equality(names(x), names(y));
}
/// A joined record holds what both records hold.
pub(crate) broadcast proof fn joined_types(t: &TypeTable, a: Ty, b: Ty, mode: Pairing, f: Seq<ObjectProp>, c: Ty)
    requires #[trigger] joining(t, a, b, mode, f, f.len() as int), #[trigger] fields(c) == Some(f), mode is Join,
    ensures joins(a, b, c),
{
    broadcast use { crate::adapters::sound, crate::form::laws::lists, crate::form::laws::covariant };
    let (x, y) = (fields(a).unwrap(), fields(b).unwrap());
    assert(form::<TyKind>(a).sound() && form::<TyKind>(b).sound());
    assert(labels(x) =~= labels(f));
    assert forall |i: int| 0 <= i < x.len() implies names(y).contains((#[trigger] x[i]).name) && placed(x[i], f) by {
        let j = choose |j: int| 0 <= j < y.len() && pairs(t, x[i], #[trigger] y[j], mode, one(a, b, mode)) && covers(x[i], y[j], f[i]) && joins(x[i].ty, y[j].ty, f[i].ty);
        assert(labels(y)[j] == x[i].name && f[i].name == x[i].name);
    }
    same_names(x, y);
    assert forall |j: int| 0 <= j < y.len() implies placed(#[trigger] y[j], f) by {
        assert(labels(y)[j] == y[j].name);
        label(x, y[j].name);
        let i = choose |i: int| 0 <= i < x.len() && (#[trigger] x[i]).name == y[j].name;
        let k = choose |k: int| 0 <= k < y.len() && pairs(t, x[i], #[trigger] y[k], mode, one(a, b, mode)) && covers(x[i], y[k], f[i]) && joins(x[i].ty, y[k].ty, f[i].ty);
        assert(y[k].name == y[j].name && k == j && f[i].name == y[j].name);
    }
    assert(widens(a, c) && widens(b, c));
}
}
}
