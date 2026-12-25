use crate::{adapters::{Kind, form, layout, props}, form::{distinct, joins, names, within}};
verus! {
broadcast use { crate::adapters::sound, laws::joined_types };
use laws::{fields, record, joined, joining, matched, one, paired, pairs};
pub(super) open spec fn located(f: Seq<ObjectProp>, name: NameId, found: Option<usize>) -> bool {
    match found { Some(i) => i < f.len() && f[i as int].name == name, None => forall |j: int| 0 <= j < f.len() ==> #[trigger] f[j].name != name }
}
pub(crate) mod laws {
use super::*;
use crate::form::laws::{placed, widens};
pub(crate) open spec fn record(ty: Ty) -> Option<PropertiesId> { match form::<TyKind>(ty) { TyKind::Object { props, index: None } => Some(props), _ => None } }
pub(crate) open spec fn fields(ty: Ty) -> Option<Seq<ObjectProp>> { match record(ty) { Some(p) => Some(props(p)), None => None } }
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
