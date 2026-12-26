use crate::{adapters::{form, props}, form::{distinct, within}, joins::laws::{later, stores}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, later, laws::pushed, laws::shared, laws::complete };
pub(crate) use laws::{carries, covers, extended, joined, lacks, placed};
pub(super) open spec fn located(f: Seq<ObjectProp>, name: NameId, found: Option<usize>) -> bool {
    match found { Some(i) => i < f.len() && f[i as int].name == name, None => lacks(f, name) }
}
pub(crate) open spec fn record(kind: TyKind) -> Option<PropertiesId> { match kind { TyKind::Layout(Layout::Object { props, index: None }) => Some(props), _ => None } }
/// Each field keeps its type, or is boxed because its slot is. A record reads a boxed slot as a boxed value.
pub(crate) open spec fn boxes(a: Seq<ObjectProp>, slots: Seq<ObjectProp>, b: Seq<ObjectProp>) -> bool {
    &&& b.len() <= a.len() && forall |i: int| #![trigger b[i]] 0 <= i < b.len() ==> b[i] == a[i] || b[i] == (ObjectProp { ty: Ty::DYNAMIC, ..a[i] })
    &&& forall |i: int, k: int| 0 <= i < b.len() && 0 <= k < slots.len() && (#[trigger] b[i]).name == (#[trigger] slots[k]).name && slots[k].ty == Ty::DYNAMIC ==> b[i].ty == Ty::DYNAMIC
}
pub(crate) mod laws {
    use super::*;
pub(crate) open spec fn lacks(f: Seq<ObjectProp>, name: NameId) -> bool { forall |j: int| 0 <= j < f.len() ==> (#[trigger] f[j]).name != name }
/// The slot holds what the field holds. It can be absent if the field can, and code writes it if it writes the field.
pub(crate) open spec fn covers(list: Seq<Ty>, x: ObjectProp, y: ObjectProp) -> bool { x.name == y.name && (x.optional ==> y.optional) && (y.readonly ==> x.readonly) && stores(list, x.ty, y.ty) }
pub(crate) open spec fn placed(list: Seq<Ty>, x: ObjectProp, y: Seq<ObjectProp>) -> bool { exists |k: int| 0 <= k < y.len() && covers(list, x, #[trigger] y[k]) }
/// The second record has a slot for each field of the first, and every other slot can be absent.
pub(crate) open spec fn carries(list: Seq<Ty>, x: Seq<ObjectProp>, y: Seq<ObjectProp>) -> bool {
    &&& forall |i: int| 0 <= i < x.len() ==> placed(list, #[trigger] x[i], y)
    &&& forall |k: int| 0 <= k < y.len() && lacks(x, (#[trigger] y[k]).name) ==> y[k].optional
}
/// The first fields of the left record, each with what the field of that name in the right record holds.
pub(crate) open spec fn joined(list: Seq<Ty>, x: Seq<ObjectProp>, y: Seq<ObjectProp>, n: int, f: Seq<ObjectProp>) -> bool {
    &&& n <= f.len() && n <= x.len() && forall |i: int| #![trigger x[i]] #![trigger f[i]] 0 <= i < n ==> covers(list, x[i], f[i]) && (lacks(y, x[i].name) ==> f[i].optional)
    &&& forall |i: int, j: int| 0 <= i < n && 0 <= j < y.len() && (#[trigger] f[i]).name == (#[trigger] y[j]).name ==> covers(list, y[j], f[i])
}
/// The fields of the left record and the first ones that only the right record has.
pub(crate) open spec fn extended(list: Seq<Ty>, x: Seq<ObjectProp>, y: Seq<ObjectProp>, n: int, f: Seq<ObjectProp>) -> bool {
    &&& joined(list, x, y, x.len() as int, f) && distinct(f)
    &&& forall |k: int| x.len() <= k < f.len() ==> f[k].optional && exists |j: int| 0 <= j < n && #[trigger] y[j].name == (#[trigger] f[k]).name
    &&& forall |j: int| 0 <= j < n ==> placed(list, #[trigger] y[j], f)
}
    pub(crate) broadcast proof fn pushed(list: Seq<Ty>, p: ObjectProp, f: Seq<ObjectProp>, q: ObjectProp)
        ensures #[trigger] placed(list, p, f.push(q)) == (placed(list, p, f) || covers(list, p, q)),
    {
        assert(f.push(q)[f.len() as int] == q);
        if placed(list, p, f) { let k = choose |k: int| 0 <= k < f.len() && covers(list, p, #[trigger] f[k]); assert(f.push(q)[k] == f[k]); }
    }
    pub(crate) broadcast proof fn shared(list: Seq<Ty>, x: Seq<ObjectProp>, y: Seq<ObjectProp>, n: int, f: Seq<ObjectProp>, i: int, j: int)
        requires #[trigger] joined(list, x, y, n, f), 0 <= i < n, 0 <= j < y.len(), (#[trigger] x[i]).name == (#[trigger] y[j]).name,
        ensures placed(list, y[j], f),
    { assert(f[i].name == y[j].name); }
    pub(crate) broadcast proof fn complete(list: Seq<Ty>, x: Seq<ObjectProp>, y: Seq<ObjectProp>, n: int, f: Seq<ObjectProp>)
        requires #[trigger] extended(list, x, y, n, f), n == y.len(),
        ensures carries(list, x, f), carries(list, y, f),
    {
        assert forall |i: int| 0 <= i < x.len() implies placed(list, #[trigger] x[i], f) by { assert(covers(list, x[i], f[i])); }
        assert forall |k: int| 0 <= k < f.len() && lacks(x, (#[trigger] f[k]).name) implies f[k].optional by { if k < x.len() { assert(x[k].name == f[k].name); } }
    }
}
}
