use crate::{Absence, adapters::{Kind, ObjectProp, float, form, items, ordered, props, root, settled, whole}, law::Order};
verus! {
/// A value at run time. An object is the location that holds it.
pub(crate) enum Content {
    Undefined, Null, Boolean(bool), Number(u64), BigInt(int), String(TypeName), Symbol(nat), Regex(RegexShape),
    Caught(Box<Content>), Object(nat), Other(TyKind, nat),
}
#[verifier::inline]
pub(crate) open spec fn kind_of(ty: Ty) -> TyKind { form(ty) }
pub(crate) open spec fn distinct(f: Seq<ObjectProp>) -> bool { forall |i: int, j: int| 0 <= i < j < f.len() ==> #[trigger] f[i].name != #[trigger] f[j].name }
pub(crate) open spec fn single(ty: Ty) -> bool { !(kind_of(ty) is Union) && ty != Ty::BOTTOM && ty != Ty::NEVER }
pub(crate) open spec fn canonical(s: Seq<Ty>) -> bool { ordered(s) && forall |i: int| 0 <= i < s.len() ==> single(#[trigger] s[i]) }
impl Kind for TyKind {
    type Layout = Layout;
    open(crate) spec fn held(layout: Option<Layout>) -> Self { match layout { Some(l) => TyKind::Layout(l), None => TyKind::Bottom } }
    open(crate) spec fn built_in() -> Seq<Self> { INITIAL_KINDS@ }
    open(crate) spec fn sound(self) -> bool { match self { TyKind::Union(l) => canonical(items(l)), TyKind::Layout(Layout::Record(p) | Layout::Instance { fields: p, .. }) => distinct(props(p)), _ => true } }
    open(crate) spec fn object(self) -> Option<ObjectId> { match self { TyKind::At(o) => Some(o), _ => None } }
    open(crate) spec fn same(a: Ty, b: Ty) -> bool {
        &&& forall |v: Content| #![trigger admits(a, v)] #![trigger admits(b, v)] admits(a, v) == admits(b, v)
        &&& (a == Ty::BOTTOM) == (b == Ty::BOTTOM) && refers(a) == refers(b) && nullish(a) == nullish(b)
    }
    open(crate) spec fn leads(a: Ty, b: Ty) -> bool {
        Self::same(a, b) && match (kind_of(a), kind_of(b)) {
            (TyKind::Layout(Layout::Promise(v, r)), TyKind::Layout(other)) => other matches Layout::Promise(w, q) && Self::same(v, w) && Self::same(r, q),
            (TyKind::Union(_), _) | (TyKind::At(_), TyKind::At(_)) | (TyKind::Caught(_), TyKind::Caught(_)) | (TyKind::Layout(_), TyKind::Layout(_)) => true,
            _ => a == b,
        }
    }
}
pub(crate) open spec fn alternatives(ty: Ty) -> Seq<Ty> { match kind_of(ty) { TyKind::Union(l) => items(l), _ => seq![ty] } }
pub(crate) open spec fn integral(kind: TyKind) -> bool {
    match kind { TyKind::Int32 => true, TyKind::NumberLiteral(n) => whole(float(n)) matches Some(i) && i32::MIN <= i <= i32::MAX, _ => false }
}
/// Whether a location of one kind holds the value itself. A union holds what its members hold.
pub(crate) open spec fn fits(ty: Ty, v: Content) -> bool decreases v, 0nat {
    match (kind_of(ty), v) {
        (TyKind::Open | TyKind::Dynamic | TyKind::BoxedReason, _) => true,
        (TyKind::Void, Content::Undefined) | (TyKind::Null, Content::Null) | (TyKind::Boolean, Content::Boolean(_)) | (TyKind::Number, Content::Number(_))
        | (TyKind::BigInt, Content::BigInt(_)) | (TyKind::String, Content::String(_)) | (TyKind::Symbol, Content::Symbol(_)) => true,
        (TyKind::NumberLiteral(a), Content::Number(b)) => a == b,
        (TyKind::Int32, Content::Number(n)) => integral(TyKind::NumberLiteral(n)),
        (TyKind::BooleanLiteral(a), Content::Boolean(b)) => a == b,
        (TyKind::Literal(a), Content::String(b)) => a == b,
        (TyKind::Regex(s), Content::Regex(r)) => r.le(s),
        (TyKind::Caught(reason), Content::Caught(v)) => admits(reason, *v),
        (TyKind::At(o), Content::Object(r)) => root(o) == r,
        (TyKind::Timer | TyKind::Native(_) | TyKind::Integer(_) | TyKind::WitCarrier(_) | TyKind::Variant(_) | TyKind::Layout(_), Content::Other(kind, _)) => settled(kind_of(ty)) == kind,
        _ => false,
    }
}
pub(crate) open spec fn admits(ty: Ty, v: Content) -> bool decreases v, 1nat { exists |i: int| 0 <= i < alternatives(ty).len() && fits(#[trigger] alternatives(ty)[i], v) }
pub(crate) open spec fn held(s: Seq<Ty>, v: Content) -> bool { exists |i: int| 0 <= i < s.len() && admits(#[trigger] s[i], v) }
pub(crate) open spec fn within(a: Ty, b: Ty) -> bool { forall |v: Content| #![trigger admits(a, v)] #![trigger admits(b, v)] admits(a, v) ==> admits(b, v) }
/// The second list holds each value of the first. Unless it holds everything, it names no other object or function.
pub(crate) open spec fn keeps(a: Seq<Ty>, b: Seq<Ty>) -> bool {
    forall |v: Content| #![trigger held(a, v)] #![trigger held(b, v)] if held(a, v) { held(b, v) } else { held(b, v) && (v is Object || v is Other) ==> forall |w: Content| held(b, w) }
}
pub(crate) open spec fn joins(a: Ty, b: Ty, j: Ty) -> bool { keeps(seq![a, b], seq![j]) && (j == Ty::BOTTOM ==> a == j && b == j) }

pub(crate) open spec fn lacking(states: Option<Absence>, v: Content) -> bool { states matches Some(s) && (v is Undefined && !(s is Null) || v is Null && !(s is Undefined)) }
pub(crate) open spec fn every(ty: Ty, p: spec_fn(TyKind) -> bool) -> bool { forall |i: int| 0 <= i < alternatives(ty).len() ==> p(kind_of(#[trigger] alternatives(ty)[i])) }
pub(crate) open spec fn nullish(ty: Ty) -> bool { every(ty, |kind: TyKind| kind is Void || kind is Null) }
pub(crate) open spec fn refers(ty: Ty) -> bool { !every(ty, |kind: TyKind| !kind.refers()) }
pub(crate) open spec fn named(ty: Ty) -> bool { every(ty, |kind: TyKind| !kind.unnamed()) }
/// The value is a primitive other than a symbol.
pub(crate) open spec fn textual(v: Content) -> bool { v is Undefined || v is Null || v is Boolean || v is Number || v is BigInt || v is String }
pub(crate) open spec fn identified(v: Content) -> bool { !textual(v) && !(v is Symbol) }
pub(crate) open spec fn carries(v: Content, r: nat) -> bool decreases v { match v { Content::Object(o) => o == r, Content::Caught(thrown) => carries(*thrown, r), _ => false } }

pub(crate) mod laws {
    use super::*;
    use crate::adapters::{built_in, follows, sound, unique};
    pub(crate) broadcast group lists { constants, built_in, alone, member, kept, inserted, pushed, replaced, next, spread, carried, sound, Seq::<_>::lemma_take_len, follows }
    pub(crate) broadcast proof fn constants(ty: Ty)
        ensures match #[trigger] kind_of(ty) { TyKind::Void => ty == Ty::VOID, TyKind::Null => ty == Ty::NULL, _ => true },
    { broadcast use { built_in, unique }; let kinds = (TyKind::built_in(), kind_of(Ty::VOID), kind_of(Ty::NULL)); }
    pub(crate) broadcast proof fn alone(ty: Ty, v: Content)
        requires !(kind_of(ty) is Union),
        ensures #![trigger admits(ty, v)] #![trigger fits(ty, v)] admits(ty, v) == fits(ty, v),
    { if fits(ty, v) { assert(fits(alternatives(ty)[0], v)); } }
    pub(crate) broadcast proof fn member(ty: Ty, i: int)
        requires 0 <= i < alternatives(ty).len(),
        ensures #[trigger] alternatives(ty)[i] == ty && !(kind_of(ty) is Union) || single(alternatives(ty)[i]),
    { broadcast use sound; }
    pub(crate) broadcast proof fn spread(ty: Ty, v: Content)
        ensures #![trigger held(alternatives(ty), v)] #![trigger alternatives(ty), admits(ty, v)] held(alternatives(ty), v) == admits(ty, v),
    { broadcast use member, alone; }
    pub(crate) broadcast proof fn carried(ty: Ty, v: Content, r: nat) ensures #![trigger admits(ty, v), carries(v, r)] v matches Content::Caught(w) ==> carries(v, r) == carries(*w, r) && (kind_of(ty) matches TyKind::Caught(reason) ==> admits(ty, v) == admits(reason, *w)) { broadcast use alone; }
    pub(crate) broadcast proof fn kept(s: Seq<Ty>, ty: Ty, v: Content) requires #[trigger] keeps(s, seq![ty]), ensures #[trigger] admits(ty, v) == held(seq![ty], v) { pushed(Seq::empty(), ty, v); }
    pub(crate) broadcast proof fn inserted(s: Seq<Ty>, i: int, ty: Ty, v: Content)
        requires 0 <= i <= s.len(),
        ensures #[trigger] held(s.insert(i, ty), v) == (held(s, v) || admits(ty, v)),
    {
        let z = s.insert(i, ty);
        assert(z[i] == ty);
        assert(forall |j: int| 0 <= j < s.len() ==> #[trigger] s[j] == z[if j < i { j } else { j + 1 }]);
    }
    pub(crate) broadcast proof fn pushed(s: Seq<Ty>, ty: Ty, v: Content)
        ensures #[trigger] held(s.push(ty), v) == (held(s, v) || admits(ty, v)),
    { inserted(s, s.len() as int, ty, v); assert(s.push(ty) =~= s.insert(s.len() as int, ty)); }
    pub(crate) broadcast proof fn replaced(s: Seq<Ty>, n: int, ty: Ty)
        requires 0 <= n < s.len(),
        ensures (#[trigger] s.update(n, ty)).take(n + 1) == s.take(n).push(ty),
    {}
    pub(crate) broadcast proof fn next(s: Seq<Ty>, n: int, m: int, v: Content)
        requires 0 <= n < s.len(), m == n + 1,
        ensures #![trigger held(s.take(m), v), s.take(n)] #![trigger held(s.take(n), v), s.take(m)] held(s.take(m), v) == (held(s.take(n), v) || admits(s[n], v)),
    { pushed(s.take(n), s[n], v); assert(s.take(m) =~= s.take(n).push(s[n])); }
}
}
