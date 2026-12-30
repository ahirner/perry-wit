use crate::{adapters::props, form::{Content, admits, alternatives, distinct, held, within}, joins::laws::{stores, stores_all, types}};
verus! {
broadcast use { crate::form::laws::lists, laws::pushed };
pub(crate) use laws::{carries, integer_type};
use laws::*;
/// A dictionary has one slot for every member.
pub(super) closed spec fn uses(kind: TyKind, name: NameId, at: int) -> bool {
    match kind {
        TyKind::Layout(Layout::Dictionary(_)) => at == 0,
        TyKind::Layout(Layout::Record(p) | Layout::Instance { fields: p, .. }) => 0 <= at < props(p).len() && props(p)[at].name == name,
        _ => false,
    }
}
spec fn read_as(t: &TypeTable, slot: Ty) -> Ty { match t.look(slot) { TyKind::Integer(domain) => integer_type(domain), _ => slot } }
/// A read of an object other than a record can give any value.
spec fn gives(t: &TypeTable, kind: TyKind, name: NameId, v: Content) -> bool {
    match kind {
        TyKind::Layout(Layout::Dictionary(ty)) => v is Undefined || admits(read_as(t, ty), v),
        TyKind::Layout(Layout::Record(p)) => v is Undefined && !names(props(p), props(p).len() as int, name)
            || exists |k: int| 0 <= k < props(p).len() && (#[trigger] props(p)[k]).name == name && (v is Undefined && props(p)[k].optional || admits(read_as(t, props(p)[k].ty), v)),
        _ => true,
    }
}
spec fn lacks(t: &TypeTable, name: NameId) -> spec_fn(Ty) -> bool { |arm: Ty| t.look(arm) matches TyKind::Layout(Layout::Record(p)) && !names(props(p), props(p).len() as int, name) }
/// A field answers only if a record has a slot for it. If a prototype or a write can add the member, it is never `undefined`.
pub(super) closed spec fn finds(t: &TypeTable, ty: Ty, name: NameId, added: bool, out: Read) -> bool {
    let (arms, read) = (alternatives(t.now(ty)), if let Read::Field(read) = out { read } else { Ty::BOTTOM });
    out is Supplied && added || out is Foreign && !arms.all(|arm: Ty| t.look(arm) matches TyKind::Layout(Layout::Record(_) | Layout::Dictionary(_)))
        || (out is Field ==> !arms.all(lacks(t, name))) && (added ==> read != Ty::BOTTOM && !admits(read, Content::Undefined))
        && forall |i: int, v: Content| 0 <= i < arms.len() && #[trigger] gives(t, t.look(arms[i]), name, v) ==> admits(read, v) || read == Ty::BOTTOM && v is Undefined
}
/// Where the copy can leave the literal as it was, the field also holds the earlier one.
pub(super) closed spec fn overlays(earlier: Option<ObjectProp>, copied: ObjectProp, skips: bool, out: ObjectProp) -> bool {
    &&& out.name == copied.name && within(copied.ty, out.ty)
    &&& skips || copied.optional ==> match earlier { Some(field) => within(field.ty, out.ty) && (field.optional ==> out.optional), None => out.optional }
}
mod laws {
    use super::*;
    pub(crate) open spec fn integer_type(domain: crate::numeric::Integer) -> Ty { if domain.bits() == 64 { Ty::BIGINT } else { Ty::NUMBER } }
    /// Code writes the slot if it writes the field.
    pub(crate) open spec fn covers(list: Seq<Ty>, x: ObjectProp, y: ObjectProp) -> bool { x.name == y.name && (x.optional ==> y.optional) && (y.readonly ==> x.readonly) && stores(list, x.ty, y.ty) }
    pub(crate) open spec fn placed(list: Seq<Ty>, x: ObjectProp, y: Seq<ObjectProp>) -> bool { exists |k: int| 0 <= k < y.len() && covers(list, x, #[trigger] y[k]) }
    pub(crate) open spec fn names(f: Seq<ObjectProp>, n: int, name: NameId) -> bool { exists |k: int| 0 <= k < n && (#[trigger] f[k]).name == name }
    /// The second record has a slot for each field of the first, and every other slot can be absent.
    pub(crate) open spec fn carries(list: Seq<Ty>, x: Seq<ObjectProp>, y: Seq<ObjectProp>) -> bool {
        &&& forall |i: int| 0 <= i < x.len() ==> placed(list, #[trigger] x[i], y)
        &&& forall |k: int| 0 <= k < y.len() ==> (#[trigger] y[k]).optional || names(x, x.len() as int, y[k].name)
    }
    /// The record carries the first `n` fields of one and `m` of the other, and what the other has under their names.
    pub(crate) open spec fn joined(list: Seq<Ty>, x: Seq<ObjectProp>, n: int, y: Seq<ObjectProp>, m: int, f: Seq<ObjectProp>) -> bool {
        &&& distinct(f) && forall |i: int| 0 <= i < n ==> placed(list, #[trigger] x[i], f)
        &&& forall |j: int| 0 <= j < y.len() && (j < m || names(x, n, y[j].name)) ==> placed(list, #[trigger] y[j], f)
        &&& forall |k: int| 0 <= k < f.len() ==> (names(x, n, (#[trigger] f[k]).name) || f[k].optional && names(y, m, f[k].name)) && (f[k].optional || names(y, y.len() as int, f[k].name))
    }
    pub(crate) broadcast proof fn pushed(list: Seq<Ty>, p: ObjectProp, f: Seq<ObjectProp>, q: ObjectProp)
        ensures #[trigger] placed(list, p, f.push(q)) == (placed(list, p, f) || covers(list, p, q)),
    {
        assert(f.push(q)[f.len() as int] == q);
        assert(forall |k: int| 0 <= k < f.len() ==> #[trigger] f[k] == f.push(q)[k]);
    }
}
}
