use crate::{Absence, adapters::{Contents, Kind, NameId, ObjectProp, before, float, form, items, ordered, props, root, settled, whole}, law::Order};
verus! {

/// A value at run time. An object is the location that holds it.
pub(crate) enum Content {
    Undefined, Null, Boolean(bool), Number(u64), BigInt(int), String(TypeName), Symbol(nat), Regex(bool, (u8, bool)),
    Caught(Box<Content>), Object(nat), Other(TyKind, nat),
}

pub(crate) open spec fn distinct(f: Seq<ObjectProp>) -> bool { forall |i: int, j: int| 0 <= i < j < f.len() ==> #[trigger] f[i].name != #[trigger] f[j].name }
pub(crate) open spec fn single(ty: Ty) -> bool { !(form::<TyKind>(ty) is Union) && ty != Ty::BOTTOM && ty != Ty::NEVER }
/// The canonical members of a union.
pub(crate) open spec fn canonical(s: Seq<Ty>) -> bool { ordered(s) && forall |i: int| 0 <= i < s.len() ==> single(#[trigger] s[i]) }
impl Kind for TyKind {
    type Layout = Layout;
    type Callee = Callee;
    open(crate) spec fn held(layout: Option<Layout>) -> Self { match layout { Some(l) => TyKind::Layout(l), None => TyKind::Bottom } }
    open(crate) spec fn callee(self) -> Option<Callee> { match self { TyKind::Layout(Layout::Function(c)) if !(c is Declared) => Some(c), _ => None } }
    open(crate) spec fn built_in() -> Seq<Self> { INITIAL_KINDS@ }
    open(crate) spec fn sound(self) -> bool { match self { TyKind::Union(l) => canonical(items(l)), TyKind::Layout(Layout::Record(p) | Layout::Instance { fields: p, .. }) => distinct(props(p)), _ => true } }
    open(crate) spec fn object(self) -> Option<ObjectId> { match self { TyKind::At(o) => Some(o), _ => None } }
    open(crate) spec fn union(self) -> bool { self is Union }
    open(crate) spec fn slotted(self) -> bool { self is Caught || self is Union || self is Layout && !(self matches TyKind::Layout(Layout::Function(c)) && !(c is Declared)) }
}
impl Contents for TyKind {
    /// Both types admit the same values.
    open(crate) spec fn same(a: Ty, b: Ty) -> bool {
        &&& forall |v: Content| #![trigger admits(a, v)] #![trigger admits(b, v)] admits(a, v) == admits(b, v)
        &&& (a == Ty::BOTTOM) == (b == Ty::BOTTOM) && known(a) == known(b) && refers(a) == refers(b) && calls(a) == calls(b) && nullish(a) == nullish(b)
    }
    open(crate) spec fn alike(self, other: Self) -> bool {
        match (self, other) {
            (TyKind::Layout(a), TyKind::Layout(b)) => match (a, b) {
                (Layout::Promise(v, r), Layout::Promise(w, q)) => Self::same(v, w) && Self::same(r, q),
                (Layout::Collection { class: b, slots: x }, Layout::Collection { class: c, slots: y }) => b == c && items(x).len() == items(y).len(),
                (Layout::Instance { class: a, .. }, Layout::Instance { class: b, .. }) => a == b,
                (Layout::Function(c), Layout::Function(d)) => c is Declared && d is Declared,
                (Layout::Array(_), Layout::Array(_)) | (Layout::Tuple(_), Layout::Tuple(_)) | (Layout::Record(_) | Layout::Dictionary(_), Layout::Record(_) | Layout::Dictionary(_)) => true,
                _ => false,
            },
            (TyKind::Caught(_), TyKind::Caught(_)) => true,
            _ => false,
        }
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
        | (TyKind::BigInt, Content::BigInt(_)) | (TyKind::String, Content::String(_)) | (TyKind::Symbol, Content::Symbol(_)) => true,
        (TyKind::NumberLiteral(a), Content::Number(b)) => a == b,
        (TyKind::Int32, Content::Number(n)) => integral(TyKind::NumberLiteral(n)),
        (TyKind::BooleanLiteral(a), Content::Boolean(b)) => a == b,
        (TyKind::Literal(a), Content::String(b)) => a == b,
        (TyKind::Regex(s), Content::Regex(global, captures)) => (RegexShape { global: Some(global), captures: Some(captures) }).le(s),
        (TyKind::Caught(reason), Content::Caught(v)) => admits(reason, *v),
        (TyKind::At(o), Content::Object(r)) => root(o) == r,
        (TyKind::Timer | TyKind::Native(_) | TyKind::Integer(_) | TyKind::WitCarrier(_) | TyKind::Variant(_) | TyKind::Layout(_), Content::Other(kind, _)) => settled(form::<TyKind>(ty)) == kind,
        _ => false,
    }
}
pub(crate) open spec fn any(s: Seq<Ty>, v: Content) -> bool decreases v, 1nat { exists |i: int| 0 <= i < s.len() && fits(#[trigger] s[i], v) }
pub(crate) open spec fn admits(ty: Ty, v: Content) -> bool decreases v, 2nat { any(alternatives(ty), v) }
pub(crate) open spec fn within(a: Ty, b: Ty) -> bool { forall |v: Content| #![trigger admits(a, v)] #![trigger admits(b, v)] admits(a, v) ==> admits(b, v) }
pub(crate) open spec fn carried(a: Seq<Ty>, b: Seq<Ty>) -> bool { forall |v: Content| #![trigger any(a, v)] #![trigger any(b, v)] any(a, v) ==> any(b, v) }
pub(crate) open spec fn holds_all(from: Seq<Ty>, ty: Ty) -> bool { forall |i: int| 0 <= i < from.len() ==> within(#[trigger] from[i], ty) }

pub(crate) open spec fn lacking(states: Option<Absence>, v: Content) -> bool { states matches Some(s) && (v is Undefined && !(s is Null) || v is Null && !(s is Undefined)) }

/// The one state that a type of an absence admits.
pub(crate) open spec fn absent(ty: Ty) -> Option<Absence> { match form::<TyKind>(ty) { TyKind::Void => Some(Absence::Undefined), TyKind::Null => Some(Absence::Null), _ => None } }
/// The type holds `null` or `undefined` and nothing else.
pub(crate) open spec fn nullish(ty: Ty) -> bool { forall |i: int| 0 <= i < alternatives(ty).len() ==> absent(#[trigger] alternatives(ty)[i]).is_some() }
/// The type holds no value that is present.
pub(crate) open spec fn vacant(ty: Ty) -> bool { nullish(ty) || form::<TyKind>(ty) is Never || form::<TyKind>(ty) is Bottom }
pub(crate) open spec fn runs(ty: Ty) -> bool { form::<TyKind>(ty) matches TyKind::At(o) && crate::adapters::runs::<TyKind>(o).is_some() }
pub(crate) open spec fn plain(ty: Ty) -> bool { runs(ty) || form::<TyKind>(ty) is Void || form::<TyKind>(ty) is Null || form::<TyKind>(ty) is Never }
pub(crate) open spec fn named(s: Seq<Ty>) -> bool { forall |i: int| 0 <= i < s.len() ==> plain(#[trigger] s[i]) }
/// The type holds no function except those that it lists.
pub(crate) open spec fn known(ty: Ty) -> bool { named(alternatives(ty)) }
pub(crate) open spec fn all_known(s: Seq<Ty>) -> bool { forall |i: int| 0 <= i < s.len() ==> known(#[trigger] s[i]) }
pub(crate) open spec fn refers(ty: Ty) -> bool { exists |i: int| 0 <= i < alternatives(ty).len() && form::<TyKind>(#[trigger] alternatives(ty)[i]).refers() }
pub(crate) open spec fn calls(ty: Ty) -> bool { exists |i: int| 0 <= i < alternatives(ty).len() && runs(#[trigger] alternatives(ty)[i]) }

/// The value is the object, or a thrown value that carries it.
pub(crate) open spec fn carries(v: Content, r: nat) -> bool decreases v { match v { Content::Object(o) => o == r, Content::Caught(thrown) => carries(*thrown, r), _ => false } }
/// `named` has the location of every object that a value of the type is or carries.
pub(crate) open spec fn covers(named: Ty, ty: Ty) -> bool { forall |v: Content, r: nat| #[trigger] admits(ty, v) && #[trigger] carries(v, r) ==> at(named, r) }
pub(crate) open spec fn at(ty: Ty, r: nat) -> bool { exists |i: int| 0 <= i < alternatives(ty).len() && (form::<TyKind>(#[trigger] alternatives(ty)[i]) matches TyKind::At(o) && root(o) == r) }
/// An object of the kind can be a record, or can be anything else.
pub(crate) open spec fn can_be_one(t: &crate::TypeTable, ty: Ty, record: bool) -> bool { t.look(ty).is_record() != Some(!record) }
pub(crate) open spec fn can_be(t: &crate::TypeTable, ty: Ty, record: bool) -> bool { exists |i: int| 0 <= i < alternatives(t.now(ty)).len() && can_be_one(t, #[trigger] alternatives(t.now(ty))[i], record) }
/// One object can have both types.
pub(crate) open spec fn meet(t: &crate::TypeTable, a: Ty, b: Ty) -> bool {
    exists |i: int, j: int| 0 <= i < alternatives(t.now(a)).len() && 0 <= j < alternatives(t.now(b)).len() && match (t.look(#[trigger] alternatives(t.now(a))[i]).is_record(), t.look(#[trigger] alternatives(t.now(b))[j]).is_record()) { (Some(r), Some(q)) => r == q, _ => true }
}
/// The value is an object or a function.
pub(crate) open spec fn identified(v: Content) -> bool {
    !(v is Undefined || v is Null || v is Boolean || v is Number || v is BigInt || v is String || v is Symbol)
}
/// The value passes the check of a store to a slot of the type, which does not tell objects or functions apart.
pub(crate) open spec fn accepts(ty: Ty, v: Content) -> bool { admits(ty, v) || identified(v) && refers(ty) }

/// Every object and function that the type names is one that a type of the list names.
pub(crate) open spec fn gathers(from: Seq<Ty>, ty: Ty) -> bool {
    lists(ty) ==> forall |v: Content| #[trigger] admits(ty, v) && nameable(v) ==> exists |i: int| 0 <= i < from.len() && admits(#[trigger] from[i], v)
}
/// A type that is not dynamic lists the objects and functions that it admits.
pub(crate) open spec fn lists(ty: Ty) -> bool { ty != Ty::DYNAMIC && ty != Ty::OPEN }
pub(crate) open spec fn nameable(v: Content) -> bool { v is Object || v is Other }
pub(crate) open spec fn joins(a: Ty, b: Ty, j: Ty) -> bool {
    within(a, j) && within(b, j) && (known(a) && known(b) ==> known(j)) && (j == Ty::BOTTOM ==> a == j && b == j)
        && (lists(j) ==> forall |v: Content| #[trigger] admits(j, v) && nameable(v) ==> admits(a, v) || admits(b, v))
}
/// Two types of one object are the same type.
pub(crate) proof fn one_description(t: &crate::TypeTable, a: Ty, b: Ty)
    requires t.names(a), form::<TyKind>(t.now(a)) == form::<TyKind>(t.now(b)),
    ensures t.now(a) == t.now(b),
{ crate::adapters::unique::<TyKind>(t.now(a), t.now(b)); }

pub(crate) mod laws {
    use super::*;
    pub(crate) broadcast proof fn constants(ty: Ty)
        ensures
            #![trigger form::<TyKind>(ty)]
            ty == Ty::BOTTOM <==> form::<TyKind>(ty) is Bottom, ty == Ty::OPEN ==> form::<TyKind>(ty) is Open, ty == Ty::DYNAMIC ==> form::<TyKind>(ty) is Dynamic,
            ty == Ty::NEVER <==> form::<TyKind>(ty) is Never, ty == Ty::VOID <==> form::<TyKind>(ty) is Void, ty == Ty::NULL <==> form::<TyKind>(ty) is Null,
            ty == Ty::BOOLEAN ==> form::<TyKind>(ty) is Boolean, ty == Ty::NUMBER ==> form::<TyKind>(ty) is Number, ty == Ty::INT32 ==> form::<TyKind>(ty) is Int32,
            ty == Ty::STRING ==> form::<TyKind>(ty) is String, ty == Ty::BOXED_REASON ==> form::<TyKind>(ty) is BoxedReason,
    {
        broadcast use crate::adapters::built_in;
        use crate::adapters::unique;
        if ty.0 < 15 { assert(form::<TyKind>(Ty(ty.0)) == INITIAL_KINDS@[ty.0 as int]); }
        match form::<TyKind>(ty) { TyKind::Bottom => unique::<TyKind>(ty, Ty::BOTTOM), TyKind::Never => unique::<TyKind>(ty, Ty::NEVER), TyKind::Void => unique::<TyKind>(ty, Ty::VOID), TyKind::Null => unique::<TyKind>(ty, Ty::NULL), _ => {} }
    }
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
    pub(crate) broadcast group lists { constants, listed, spread, alone, member, known_alone, pushed, replaced, removed, literal, crate::adapters::follows }
    /// The types of a literal list.
    pub(crate) broadcast proof fn literal(from: Seq<Ty>, ty: Ty)
        requires #[trigger] holds_all(from, ty),
        ensures from.len() > 0 ==> within(from[0], ty), from.len() > 1 ==> within(from[1], ty), from.len() > 2 ==> within(from[2], ty),
    {}
}
}
