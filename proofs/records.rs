use crate::{adapters::props, form::{Content, admits, alternatives, distinct, held, within}, joins::laws::{stores, stores_all, types}};
verus! {
broadcast use { crate::form::laws::lists, laws::pushed };
pub(crate) use laws::{carries, integer_type};
use laws::*;
pub(super) closed spec fn normalized(x: ObjectProp, y: ObjectProp) -> bool {
    &&& x.name == y.name && x.optional == y.optional && x.readonly == y.readonly
    &&& x.ty == y.ty || x.optional && y.ty != Ty::BOTTOM && y.ty != Ty::NEVER && y.ty != Ty::DYNAMIC && within(y.ty, x.ty)
    &&& holds(x.ty, y) && compact(y)
}
pub(super) closed spec fn normalizes(x: Seq<ObjectProp>, y: Seq<ObjectProp>, n: int) -> bool {
    x.len() == y.len() && forall |i: int| 0 <= i < x.len() ==> if i < n { normalized(x[i], #[trigger] y[i]) } else { x[i] == y[i] }
}
pub(super) closed spec fn uses(kind: TyKind, name: NameId, at: int) -> bool {
    match kind {
        TyKind::Layout(Layout::Dictionary(_)) => at == 0,
        TyKind::Layout(Layout::Record(p) | Layout::Instance { fields: p, .. }) => 0 <= at < props(p).len() && props(p)[at].name == name,
        _ => false,
    }
}
spec fn read_as(t: &TypeTable, slot: Ty) -> Ty { match t.look(slot) { TyKind::Integer(domain) => integer_type(domain), _ => slot } }
spec fn gives(t: &TypeTable, kind: TyKind, name: NameId, v: Content) -> bool {
    match kind {
        TyKind::Layout(Layout::Dictionary(ty)) => v is Undefined || admits(read_as(t, ty), v),
        TyKind::Layout(Layout::Record(p)) => v is Undefined && !names(props(p), props(p).len() as int, name)
            || exists |k: int| 0 <= k < props(p).len() && (#[trigger] props(p)[k]).name == name && (v is Undefined && props(p)[k].optional || admits(read_as(t, props(p)[k].ty), v)),
        _ => true,
    }
}
spec fn lacks(t: &TypeTable, name: NameId) -> spec_fn(Ty) -> bool { |arm: Ty| t.look(arm) matches TyKind::Layout(Layout::Record(p)) && !names(props(p), props(p).len() as int, name) }
pub(super) closed spec fn finds(t: &TypeTable, ty: Ty, name: NameId, added: bool, out: Read) -> bool {
    let (arms, read) = (alternatives(t.now(ty)), if let Read::Field(read) = out { read } else { Ty::BOTTOM });
    out is Supplied && added || out is Foreign && !arms.all(|arm: Ty| t.look(arm) matches TyKind::Layout(Layout::Record(_) | Layout::Dictionary(_)))
        || (out is Field ==> !arms.all(lacks(t, name))) && (added ==> read != Ty::BOTTOM && !admits(read, Content::Undefined))
        && forall |i: int, v: Content| 0 <= i < arms.len() && #[trigger] gives(t, t.look(arms[i]), name, v) ==> admits(read, v) || read == Ty::BOTTOM && v is Undefined
}
pub(super) closed spec fn overlays(earlier: Option<ObjectProp>, copied: ObjectProp, skips: bool, out: ObjectProp) -> bool {
    &&& out.name == copied.name && within(copied.ty, out.ty)
    &&& skips || copied.optional ==> match earlier { Some(field) => within(field.ty, out.ty) && (field.optional ==> out.optional), None => out.optional }
}
mod laws {
    use super::*;
    pub(crate) open spec fn integer_type(domain: crate::numeric::Integer) -> Ty { if domain.bits() == 64 { Ty::BIGINT } else { Ty::NUMBER } }
    pub(crate) open spec fn compact(y: ObjectProp) -> bool {
        y.optional && admits(y.ty, Content::Undefined) ==> forall |v: Content| !(v is Undefined) && #[trigger] admits(y.ty, v) ==> forall |w: Content| admits(y.ty, w)
    }
    pub(crate) open spec fn holds(x: Ty, y: ObjectProp) -> bool {
        stores(x, y.ty) || y.optional && y.ty != Ty::DYNAMIC &&
            forall |v: Content| #[trigger] admits(x, v) && !(v is Undefined) ==> admits(y.ty, v)
    }
    pub(crate) open spec fn covers(x: ObjectProp, y: ObjectProp) -> bool {
        x.name == y.name && (x.optional ==> y.optional) && (y.readonly ==> x.readonly) && compact(y) && holds(x.ty, y)
    }
    pub(crate) open spec fn placed(x: ObjectProp, y: Seq<ObjectProp>) -> bool { exists |k: int| 0 <= k < y.len() && covers(x, #[trigger] y[k]) }
    pub(crate) open spec fn names(f: Seq<ObjectProp>, n: int, name: NameId) -> bool { exists |k: int| 0 <= k < n && (#[trigger] f[k]).name == name }
    pub(crate) open spec fn carries(x: Seq<ObjectProp>, y: Seq<ObjectProp>) -> bool {
        &&& forall |i: int| 0 <= i < x.len() ==> placed(#[trigger] x[i], y)
        &&& forall |k: int| 0 <= k < y.len() ==> (#[trigger] y[k]).optional || names(x, x.len() as int, y[k].name)
    }
    pub(crate) open spec fn joined(x: Seq<ObjectProp>, n: int, y: Seq<ObjectProp>, m: int, f: Seq<ObjectProp>) -> bool {
        &&& distinct(f) && forall |i: int| 0 <= i < n ==> placed(#[trigger] x[i], f)
        &&& forall |j: int| 0 <= j < y.len() && (j < m || names(x, n, y[j].name)) ==> placed(#[trigger] y[j], f)
        &&& forall |k: int| 0 <= k < f.len() ==> (names(x, n, (#[trigger] f[k]).name) || f[k].optional && names(y, m, f[k].name)) && (f[k].optional || names(y, y.len() as int, f[k].name))
    }
    pub(crate) broadcast proof fn pushed(p: ObjectProp, f: Seq<ObjectProp>, q: ObjectProp)
        ensures #[trigger] placed(p, f.push(q)) == (placed(p, f) || covers(p, q)),
    {
        assert(f.push(q)[f.len() as int] == q);
        assert(forall |k: int| 0 <= k < f.len() ==> #[trigger] f[k] == f.push(q)[k]);
    }
}
}
