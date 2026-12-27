use crate::{adapters::{form, props}, form::{Content, admits, alternatives, distinct, within}, joins::laws::{later, stores}};
verus! {
broadcast use { crate::adapters::sound, crate::form::laws::lists, later, laws::pushed, laws::shared, laws::complete, laws::collects, laws::answered, laws::appended };
pub(crate) use laws::{uses, answers, carries, collected, covers, extended, integer_type, is_record, joined, lacking, lacks, lists, placed};
pub(super) open spec fn located(f: Seq<ObjectProp>, name: NameId, found: Option<usize>) -> bool {
    match found { Some(i) => i < f.len() && f[i as int].name == name, None => lacks(f, name) }
}
pub(crate) open spec fn record(kind: TyKind) -> Option<PropertiesId> { match kind { TyKind::Layout(Layout::Record(props)) => Some(props), _ => None } }
/// A read gives what each record holds under the name, and `undefined` for a record that lacks the member. It uses
/// slots alone only if a record has one and no prototype or write can supply the member where it can be absent.
pub(super) open spec fn finds(t: &TypeTable, ty: Ty, name: NameId, added: bool, out: Read) -> bool {
    let arms = alternatives(t.now(ty));
    match out {
        Read::Field(read) => {
            &&& exists |i: int| 0 <= i < arms.len() && lists(t.look(#[trigger] arms[i]), name)
            &&& forall |i: int| 0 <= i < arms.len() ==> answers(t, #[trigger] arms[i], name, read)
            &&& added ==> forall |i: int| 0 <= i < arms.len() ==> !lacking(t.look(#[trigger] arms[i]), name)
        },
        Read::Absent => !added && forall |i: int| 0 <= i < arms.len() ==> t.look(#[trigger] arms[i]) is Layout && !lists(t.look(arms[i]), name),
        Read::Boxed => added || exists |i: int| 0 <= i < arms.len() && !is_record(t.look(#[trigger] arms[i])),
    }
}
/// A write changes every slot that a read of the same member uses, and no slot of another member.
pub(super) open spec fn changes(kind: TyKind, key: Option<NameId>, at: int, out: bool) -> bool {
    &&& forall |name: NameId| (key is None || key == Some(name)) && #[trigger] uses(kind, name, at) ==> out
    &&& key matches Some(name) ==> out ==> uses(kind, name, at)
}
/// The slot holds what each of the first `n` fields holds.
pub(crate) open spec fn collects_fields(list: Seq<Ty>, x: Seq<ObjectProp>, n: int, y: Ty) -> bool { forall |i: int| 0 <= i < n ==> stores(list, (#[trigger] x[i]).ty, y) }
/// The field holds what the copy wrote. Where the copy can leave the literal as it was, the field also holds what the
/// earlier field held, and it can be absent exactly if that field could.
pub(super) open spec fn overlays(earlier: Option<ObjectProp>, copied: ObjectProp, skips: bool, out: ObjectProp) -> bool {
    let leaves = skips || copied.optional;
    &&& out.name == copied.name && within(copied.ty, out.ty)
    &&& out.optional == (leaves && (earlier matches Some(field) ==> field.optional))
    &&& if leaves { earlier matches Some(field) ==> within(field.ty, out.ty) } else { out.ty == copied.ty }
}
/// Exactly the fields with a boxed slot are boxed. The others keep their types.
pub(crate) open spec fn boxes(a: Seq<ObjectProp>, slots: Seq<ObjectProp>, b: Seq<ObjectProp>) -> bool {
    b.len() <= a.len() && forall |i: int| #![trigger b[i]] 0 <= i < b.len() ==> b[i] == if boxed(slots, a[i].name) { ObjectProp { ty: Ty::DYNAMIC, ..a[i] } } else { a[i] }
}
pub(crate) open spec fn boxed(slots: Seq<ObjectProp>, name: NameId) -> bool { exists |k: int| 0 <= k < slots.len() && (#[trigger] slots[k]).name == name && slots[k].ty == Ty::DYNAMIC }
pub(crate) mod laws {
    use super::*;
    pub(crate) open spec fn fields(kind: TyKind) -> Seq<ObjectProp> { match kind { TyKind::Layout(Layout::Record(p) | Layout::Instance { fields: p, .. }) => props(p), _ => seq![] } }
    /// A read of the member uses this slot. A dictionary has one slot for every member.
    pub(crate) open spec fn uses(kind: TyKind, name: NameId, at: int) -> bool {
        if kind matches TyKind::Layout(Layout::Dictionary(_)) { at == 0 } else { 0 <= at < fields(kind).len() && fields(kind)[at].name == name }
    }
    pub(crate) open spec fn slot_at(kind: TyKind, at: int) -> Ty { match kind { TyKind::Layout(Layout::Dictionary(item)) => item, _ => fields(kind)[at].ty } }
    pub(crate) open spec fn is_record(kind: TyKind) -> bool { kind matches TyKind::Layout(Layout::Record(_) | Layout::Dictionary(_)) }
    pub(crate) open spec fn named(f: Seq<ObjectProp>, name: NameId) -> bool { exists |k: int| 0 <= k < f.len() && name == (#[trigger] f[k]).name }
    pub(crate) open spec fn lists(kind: TyKind, name: NameId) -> bool { kind matches TyKind::Layout(Layout::Dictionary(_)) || is_record(kind) && named(fields(kind), name) }
    /// Each slot that the record has for the name is read, and `undefined` if the record can lack the member.
    pub(crate) open spec fn holds(kind: TyKind, name: NameId, read: spec_fn(Ty) -> bool, undefined: bool) -> bool {
        &&& is_record(kind) && forall |at: int| #[trigger] uses(kind, name, at) ==> read(slot_at(kind, at)) && (at < fields(kind).len() && fields(kind)[at].optional ==> undefined)
        &&& !named(fields(kind), name) ==> undefined
    }
    /// An object of the type can be without the member.
    pub(crate) open spec fn lacking(kind: TyKind, name: NameId) -> bool {
        !named(fields(kind), name) || exists |at: int| #[trigger] uses(kind, name, at) && fields(kind)[at].optional
    }
    pub(crate) open spec fn integer_type(domain: crate::numeric::Integer) -> Ty { if domain.width() == 64 { Ty::BIGINT } else { Ty::NUMBER } }
    pub(crate) open spec fn read_as(t: &TypeTable, slot: Ty) -> Ty { match t.look(slot) { TyKind::Integer(domain) => integer_type(domain), _ => slot } }
    pub(crate) open spec fn answers(t: &TypeTable, arm: Ty, name: NameId, read: Ty) -> bool {
        holds(t.look(arm), name, |slot: Ty| within(read_as(t, slot), read), read == Ty::BOTTOM || admits(read, Content::Undefined))
    }
    pub(crate) open spec fn collected(t: &TypeTable, arm: Ty, name: NameId, values: Seq<Ty>, absent: Option<Absence>) -> bool {
        &&& holds(t.look(arm), name, |slot: Ty| values.contains(read_as(t, slot)), absent == Some(Absence::Undefined))
        &&& lists(t.look(arm), name) ==> values.len() > 0
    }
    pub(crate) broadcast proof fn appended(values: Seq<Ty>, value: Ty)
        ensures (#[trigger] values.push(value)).contains(value),
    { assert(values.push(value)[values.len() as int] == value); }
    pub(crate) broadcast proof fn collects(t: &TypeTable, arm: Ty, name: NameId, values: Seq<Ty>, absent: Option<Absence>, value: Ty)
        requires #[trigger] collected(t, arm, name, values, absent),
        ensures
            collected(t, arm, name, values, Some(Absence::Undefined)),
            collected(t, arm, name, #[trigger] values.push(value), absent), collected(t, arm, name, values.push(value), Some(Absence::Undefined)),
    {
        assert forall |x: Ty| values.contains(x) implies #[trigger] values.push(value).contains(x) by { assert(values.push(value)[values.index_of(x)] == x); }
    }
    pub(crate) broadcast proof fn answered(t: &TypeTable, arm: Ty, name: NameId, values: Seq<Ty>, absent: Option<Absence>, read: Ty)
        requires
            #[trigger] collected(t, arm, name, values, absent),
            forall |i: int| 0 <= i < values.len() ==> within(#[trigger] values[i], read),
            absent == Some(Absence::Undefined) ==> read == Ty::BOTTOM || admits(read, Content::Undefined),
        ensures #[trigger] answers(t, arm, name, read),
    {}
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
