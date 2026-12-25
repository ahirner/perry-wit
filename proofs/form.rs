use crate::{Absence, adapters::{Kind, ObjectProp, before, float, form, items, layout, open_kind, ordered, props, whole}, law::Order};
verus! {

/// A value at run time. An object of a composite kind lists what code can read from it.
pub(crate) enum Content {
    Undefined, Null, Boolean(bool), Number(u64), BigInt(int), String(TypeName), Symbol(nat), Function(FuncIdentity), Regex(bool, (u8, bool)),
    Array(Seq<Content>), Record(Seq<NameId>, Seq<Content>), Dictionary(Seq<NameId>, Seq<Content>),
    Collection(TypeName, Seq<Seq<Content>>), Promise(bool, Box<Content>), Caught(Box<Content>), Other(nat),
}
use crate::adapters::NameId;

pub(crate) open spec fn distinct(f: Seq<ObjectProp>) -> bool { forall |i: int, j: int| 0 <= i < j < f.len() ==> #[trigger] f[i].name != #[trigger] f[j].name }
pub(crate) open spec fn single(ty: Ty) -> bool { !(form::<TyKind>(ty) is Union) && ty != Ty::BOTTOM && ty != Ty::NEVER }
/// The canonical members of a union.
pub(crate) open spec fn canonical(s: Seq<Ty>) -> bool { ordered(s) && forall |i: int| 0 <= i < s.len() ==> single(#[trigger] s[i]) }
impl Kind for TyKind {
    open(crate) spec fn built_in() -> Seq<Self> { INITIAL_KINDS@ }
    open(crate) spec fn sound(self) -> bool {
        match self { TyKind::Union(l) => canonical(items(l)), TyKind::Object { props: p, .. } => distinct(props(p)), TyKind::Promise(v, _) => v != Ty::BOTTOM, _ => true }
    }
}
pub(crate) open spec fn alternatives(ty: Ty) -> Seq<Ty> { match form::<TyKind>(ty) { TyKind::Union(l) => items(l), _ => seq![ty] } }

pub(crate) open spec fn integral(kind: TyKind) -> bool {
    match kind { TyKind::Int32 => true, TyKind::NumberLiteral(n) => whole(float(n)) matches Some(i) && i32::MIN <= i <= i32::MAX, _ => false }
}
/// Whether a location of one kind holds the value itself. A union holds what its members hold.
pub(crate) open spec fn fits(ty: Ty, v: Content) -> bool decreases v, 0nat {
    match (form::<TyKind>(ty), v) {
        (TyKind::Open | TyKind::Dynamic | TyKind::BoxedReason, _) => true,
        (TyKind::Void, Content::Undefined) | (TyKind::Null, Content::Null) | (TyKind::Boolean, Content::Boolean(_)) | (TyKind::Number, Content::Number(_))
        | (TyKind::BigInt, Content::BigInt(_)) | (TyKind::String, Content::String(_)) | (TyKind::Symbol, Content::Symbol(_)) | (TyKind::Signature { .. }, Content::Function(_)) => true,
        (TyKind::NumberLiteral(a), Content::Number(b)) => a == b,
        (TyKind::Int32, Content::Number(n)) => integral(TyKind::NumberLiteral(n)),
        (TyKind::BooleanLiteral(a), Content::Boolean(b)) => a == b,
        (TyKind::Literal(a), Content::String(b)) => a == b,
        (TyKind::Func(f), Content::Function(g)) => f == g,
        (TyKind::Regex(s), Content::Regex(global, captures)) => (RegexShape { global: Some(global), captures: Some(captures) }).le(s),
        (TyKind::Cell { kind, .. }, Content::Array(_)) => kind.is_array(),
        (TyKind::Cell { kind, .. }, Content::Promise(..)) => kind.is_promise(),
        (TyKind::Array(e), Content::Array(s)) => forall |i: int| 0 <= i < s.len() ==> admits(e, #[trigger] s[i]),
        (TyKind::Tuple(l), Content::Array(s)) => s.len() == items(l).len() && forall |i: int| 0 <= i < s.len() ==> admits(items(l)[i], #[trigger] s[i]),
        (TyKind::Object { props: p, index: None }, Content::Record(n, s)) => names(props(p)) == n.to_set() && n.len() == s.len()
            && forall |i: int| 0 <= i < s.len() ==> field_fits(props(p), n[i], #[trigger] s[i]),
        (TyKind::Object { index: Some(e), .. }, Content::Dictionary(_, s)) => forall |i: int| 0 <= i < s.len() ==> admits(e, #[trigger] s[i]),
        (TyKind::Generic { base, args }, Content::Collection(b, s)) => base == b && s.len() == items(args).len()
            && forall |i: int, j: int| 0 <= i < s.len() && 0 <= j < s[i].len() ==> admits(items(args)[i], #[trigger] s[i][j]),
        (TyKind::Promise(value, reason), Content::Promise(fulfilled, v)) => admits(if fulfilled { value } else { reason }, *v),
        (TyKind::Caught(reason), Content::Caught(v)) => admits(reason, *v),
        (TyKind::Named(_) | TyKind::TypeVar(_) | TyKind::Timer | TyKind::WitCarrier(_) | TyKind::Variant(_) | TyKind::ClassConstructor(_) | TyKind::ClassInst(_), Content::Other(o)) =>
            open_kind(form::<TyKind>(ty), o),
        _ => false,
    }
}
pub(crate) open spec fn parts(v: Content) -> Seq<Content> { match v { Content::Array(s) | Content::Record(_, s) | Content::Dictionary(_, s) => s, Content::Collection(_, s) => s.flatten(), _ => seq![] } }
pub(crate) open spec fn all_within(s: Seq<Content>, ty: Ty) -> bool { forall |i: int| 0 <= i < s.len() ==> admits(ty, #[trigger] s[i]) }
/// The type admits everything that a value of the other type holds.
pub(crate) open spec fn itemizes(ty: Ty, item: Ty) -> bool { forall |v: Content| #[trigger] admits(ty, v) ==> all_within(parts(v), item) }
pub(crate) open spec fn names(p: Seq<ObjectProp>) -> Set<NameId> { p.map_values(|f: ObjectProp| f.name).to_set() }
pub(crate) open spec fn field_fits(p: Seq<ObjectProp>, name: NameId, v: Content) -> bool decreases v, 3nat {
    exists |j: int| 0 <= j < p.len() && (#[trigger] p[j]).name == name && (p[j].optional && v is Undefined || admits(p[j].ty, v))
}
pub(crate) open spec fn any(s: Seq<Ty>, v: Content) -> bool decreases v, 1nat { exists |i: int| 0 <= i < s.len() && fits(#[trigger] s[i], v) }
pub(crate) open spec fn admits(ty: Ty, v: Content) -> bool decreases v, 2nat { any(alternatives(ty), v) }
pub(crate) open spec fn within(a: Ty, b: Ty) -> bool { forall |v: Content| #![trigger admits(a, v)] #![trigger admits(b, v)] admits(a, v) ==> admits(b, v) }

pub(crate) open spec fn carried(a: Seq<Ty>, b: Seq<Ty>) -> bool { forall |v: Content| #![trigger any(a, v)] #![trigger any(b, v)] any(a, v) ==> any(b, v) }
pub(crate) open spec fn held(a: Seq<Ty>, ty: Ty) -> bool { forall |v: Content| #![trigger any(a, v)] #![trigger admits(ty, v)] any(a, v) ==> admits(ty, v) }
pub(crate) open spec fn holds_all(from: Seq<Ty>, ty: Ty) -> bool { forall |i: int| 0 <= i < from.len() ==> within(#[trigger] from[i], ty) }

pub(crate) open spec fn lacking(states: Option<Absence>, v: Content) -> bool { states matches Some(s) && (v is Undefined && !(s is Null) || v is Null && !(s is Undefined)) }

/// The type holds nothing but `null` and `undefined`.
pub(crate) open spec fn vacant(ty: Ty) -> bool { forall |i: int| 0 <= i < alternatives(ty).len() ==> (#[trigger] alternatives(ty)[i]).absence().is_some() }
pub(crate) open spec fn plain(ty: Ty) -> bool { match form::<TyKind>(ty) { TyKind::Func(_) | TyKind::Void | TyKind::Null | TyKind::Never => true, _ => false } }
pub(crate) open spec fn named(s: Seq<Ty>) -> bool { forall |i: int| 0 <= i < s.len() ==> plain(#[trigger] s[i]) }
/// The type holds no function except those that it lists.
pub(crate) open spec fn known(ty: Ty) -> bool { named(alternatives(ty)) }
pub(crate) open spec fn all_known(s: Seq<Ty>) -> bool { forall |i: int| 0 <= i < s.len() ==> known(#[trigger] s[i]) }
pub(crate) open spec fn refers(ty: Ty) -> bool { exists |i: int| 0 <= i < alternatives(ty).len() && form::<TyKind>(#[trigger] alternatives(ty)[i]).refers() }
pub(crate) open spec fn calls(ty: Ty) -> bool { exists |i: int| 0 <= i < alternatives(ty).len() && form::<TyKind>(#[trigger] alternatives(ty)[i]) is Func }
/// The type holds functions, and each of them is known.
pub(crate) open spec fn enumerated(ty: Ty) -> bool { known(ty) && calls(ty) }
pub(crate) open spec fn joins(a: Ty, b: Ty, j: Ty) -> bool {
    within(a, j) && within(b, j) && (known(a) && known(b) ==> known(j)) && (j == Ty::BOTTOM ==> a == j && b == j) && gathers(a, b, j)
}
pub(crate) open spec fn has(s: Seq<Ty>, ty: Ty) -> bool { exists |i: int| 0 <= i < s.len() && #[trigger] s[i] == ty }
/// A join names no object that neither type names.
pub(crate) open spec fn gathers(a: Ty, b: Ty, j: Ty) -> bool {
    j == Ty::DYNAMIC || forall |i: int| 0 <= i < alternatives(j).len() && form::<TyKind>(#[trigger] alternatives(j)[i]).refers()
        ==> has(alternatives(a), alternatives(j)[i]) || has(alternatives(b), alternatives(j)[i])
}
/// Two types of one object are the same type.
pub(crate) proof fn one_description(a: Ty, b: Ty)
    requires layout(a).is_some(), layout(a) == layout(b),
    ensures a == b,
{}

/// The value is an object or a function.
pub(crate) open spec fn identified(v: Content) -> bool {
    !(v is Undefined || v is Null || v is Boolean || v is Number || v is BigInt || v is String || v is Symbol)
}
/// The value passes the check of a store to a slot of the type, which does not tell objects or functions apart.
pub(crate) open spec fn accepts(ty: Ty, v: Content) -> bool { admits(ty, v) || identified(v) && refers(ty) }

pub(crate) mod laws {
    use super::*;
    /// Another record has the field, and it holds what the field holds.
    pub(crate) open spec fn placed(p: ObjectProp, y: Seq<ObjectProp>) -> bool { exists |k: int| 0 <= k < y.len() && p.name == (#[trigger] y[k]).name && (p.optional ==> y[k].optional) && within(p.ty, y[k].ty) }
    pub(crate) open spec fn fieldwise(x: Seq<ObjectProp>, y: Seq<ObjectProp>) -> bool { names(x) == names(y) && forall |i: int| 0 <= i < x.len() ==> placed(#[trigger] x[i], y) }
    pub(crate) open spec fn pairwise(x: Seq<Ty>, y: Seq<Ty>) -> bool { x.len() == y.len() && forall |i: int| 0 <= i < x.len() ==> within(#[trigger] x[i], y[i]) }
    /// Both types have one representation, and each part of the second holds what the same part of the first holds.
    pub(crate) open spec fn widens(a: Ty, j: Ty) -> bool {
        match (form::<TyKind>(a), form::<TyKind>(j)) {
            (TyKind::Array(_) | TyKind::Tuple(_), TyKind::Array(y)) => itemizes(a, y),
            (TyKind::Tuple(x), TyKind::Tuple(y)) => pairwise(items(x), items(y)),
            (TyKind::Generic { base: b, args: x }, TyKind::Generic { base: c, args: y }) => b == c && pairwise(items(x), items(y)),
            (TyKind::Promise(x, r), TyKind::Promise(y, q)) => within(x, y) && within(r, q),
            (TyKind::Caught(x), TyKind::Caught(y)) => within(x, y),
            (TyKind::Object { props: x, index: None }, TyKind::Object { props: y, index: None }) => fieldwise(props(x), props(y)),
            _ => false,
        }
    }
    proof fn field_widens(x: Seq<ObjectProp>, y: Seq<ObjectProp>, name: NameId, v: Content)
        requires fieldwise(x, y), field_fits(x, name, v),
        ensures field_fits(y, name, v),
    {
        let j = choose |j: int| 0 <= j < x.len() && (#[trigger] x[j]).name == name && (x[j].optional && v is Undefined || admits(x[j].ty, v));
        assert(placed(x[j], y));
        let k = choose |k: int| 0 <= k < y.len() && x[j].name == (#[trigger] y[k]).name && (x[j].optional ==> y[k].optional) && within(x[j].ty, y[k].ty);
        assert(admits(x[j].ty, v) ==> admits(y[k].ty, v));
        assert(y[k].name == name);
    }
    pub(crate) broadcast proof fn covariant(a: Ty, j: Ty) requires widens(a, j), ensures #[trigger] within(a, j) {
        assert forall |v: Content| admits(a, v) implies admits(j, v) by {
            alone(a, v); alone(j, v);
            match (form::<TyKind>(a), form::<TyKind>(j), v) {
                (TyKind::Array(_) | TyKind::Tuple(_), TyKind::Array(y), Content::Array(s)) => { assert(all_within(parts(v), y)); }
                (TyKind::Tuple(x), TyKind::Tuple(y), Content::Array(s)) => { assert forall |i: int| 0 <= i < s.len() implies admits(items(y)[i], #[trigger] s[i]) by { assert(admits(items(x)[i], s[i])); } }
                (TyKind::Generic { args: x, .. }, TyKind::Generic { args: y, .. }, Content::Collection(_, s)) => {
                    assert forall |i: int, k: int| 0 <= i < s.len() && 0 <= k < s[i].len() implies admits(items(y)[i], #[trigger] s[i][k]) by { assert(admits(items(x)[i], s[i][k])); }
                }
                (TyKind::Promise(x, r), TyKind::Promise(y, q), Content::Promise(fulfilled, w)) => { assert(admits(if fulfilled { x } else { r }, *w)); assert(admits(if fulfilled { y } else { q }, *w)); }
                (TyKind::Caught(x), TyKind::Caught(y), Content::Caught(w)) => { assert(admits(x, *w)); assert(admits(y, *w)); }
                (TyKind::Object { props: x, .. }, TyKind::Object { props: y, .. }, Content::Record(n, s)) => {
                    let (x, y) = (props(x), props(y));
                    assert forall |i: int| 0 <= i < s.len() implies field_fits(y, n[i], #[trigger] s[i]) by { assert(field_fits(x, n[i], s[i])); field_widens(x, y, n[i], s[i]); }
                    assert(names(x) == names(y));
                    assert(fits(j, v));
                }
                _ => { assert(!fits(a, v)); }
            }
        }
    }
    pub(crate) broadcast proof fn constants(ty: Ty)
        ensures
            #![trigger form::<TyKind>(ty)]
            ty == Ty::BOTTOM ==> form::<TyKind>(ty) is Bottom, ty == Ty::OPEN ==> form::<TyKind>(ty) is Open, ty == Ty::DYNAMIC ==> form::<TyKind>(ty) is Dynamic,
            ty == Ty::NEVER ==> form::<TyKind>(ty) is Never, ty == Ty::VOID ==> form::<TyKind>(ty) is Void, ty == Ty::NULL ==> form::<TyKind>(ty) is Null,
            ty == Ty::BOOLEAN ==> form::<TyKind>(ty) is Boolean, ty == Ty::NUMBER ==> form::<TyKind>(ty) is Number, ty == Ty::INT32 ==> form::<TyKind>(ty) is Int32,
            ty == Ty::STRING ==> form::<TyKind>(ty) is String, ty == Ty::BOXED_REASON ==> form::<TyKind>(ty) is BoxedReason,
    { broadcast use crate::adapters::built_in; if ty.0 < 15 { assert(form::<TyKind>(Ty(ty.0)) == INITIAL_KINDS@[ty.0 as int]); } }
    pub(crate) broadcast proof fn listed(s: Seq<Ty>, v: Content) ensures #[trigger] any(s, v) == exists |i: int| 0 <= i < s.len() && fits(#[trigger] s[i], v) {}
    pub(crate) broadcast proof fn spread(ty: Ty, v: Content) ensures #[trigger] admits(ty, v) == any(alternatives(ty), v) {}
    pub(crate) broadcast proof fn alone(ty: Ty, v: Content)
        requires !(form::<TyKind>(ty) is Union),
        ensures #![trigger admits(ty, v)] #![trigger fits(ty, v)] admits(ty, v) == fits(ty, v),
    { if fits(ty, v) { assert(fits(alternatives(ty)[0], v)); } }
    pub(crate) broadcast proof fn member(ty: Ty, i: int)
        requires 0 <= i < alternatives(ty).len(),
        ensures !(form::<TyKind>(#[trigger] alternatives(ty)[i]) is Union), alternatives(ty)[i] == ty || single(alternatives(ty)[i]),
    { broadcast use crate::adapters::sound; assert(form::<TyKind>(ty).sound()); }
    pub(crate) broadcast proof fn known_alone(ty: Ty)
        requires !(form::<TyKind>(ty) is Union),
        ensures #[trigger] known(ty) == plain(ty),
    { if known(ty) { assert(plain(alternatives(ty)[0])); } }
    pub(crate) broadcast proof fn pushed(s: Seq<Ty>, ty: Ty, v: Content)
        ensures #[trigger] any(s.push(ty), v) == (any(s, v) || fits(ty, v)),
    {
        assert(s.push(ty)[s.len() as int] == ty);
        if any(s, v) { let i = choose |i: int| 0 <= i < s.len() && fits(#[trigger] s[i], v); assert(s.push(ty)[i] == s[i]); }
    }
    pub(crate) broadcast proof fn replaced(s: Seq<Ty>, n: int, ty: Ty)
        requires 0 <= n < s.len(),
        ensures (#[trigger] s.update(n, ty)).take(n + 1) == s.take(n).push(ty),
    { assert(s.update(n, ty).take(n + 1) =~= s.take(n).push(ty)); }
    pub(crate) broadcast proof fn removed(s: Seq<Ty>, i: int, v: Content)
        requires 0 <= i < s.len(), #[trigger] any(s, v),
        ensures any(#[trigger] s.remove(i), v) || fits(s[i], v),
    {
        let j = choose |j: int| 0 <= j < s.len() && fits(#[trigger] s[j], v);
        if j != i { assert(s.remove(i)[if j < i { j } else { j - 1 }] == s[j]); }
    }
    pub(crate) broadcast group lists { constants, listed, spread, alone, member, known_alone, pushed, replaced, removed, literal }
    /// The types of a literal list.
    pub(crate) broadcast proof fn literal(from: Seq<Ty>, ty: Ty)
        requires #[trigger] holds_all(from, ty),
        ensures from.len() > 0 ==> within(from[0], ty), from.len() > 1 ==> within(from[1], ty), from.len() > 2 ==> within(from[2], ty),
    {}
}
}
