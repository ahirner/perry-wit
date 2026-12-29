verus! {
broadcast use { crate::form::laws::constants, passing::one_kind, contents::keeps_what_fits, contents::confines, contents::longest, contents::reaches_items, naming::shared_name, crate::adapters::interned, crate::index::positions_are_unique, crate::subscriptions::ordering::fact_unique, vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_any_succ, crate::law::any_here, receivers::records_stay_apart, Seq::<_>::lemma_take_len };
use crate::{Reader, adapters::items, form::{Content, admits, alternatives, can_be, can_be_one, identified, meet}, subscriptions::{Moment, history, reads_stay_current}};

mod naming {
use super::*;
pub(crate) enum Name { Text(Seq<u8>), Symbol(NameId) }

impl Property {
    pub(crate) open spec fn names(self, t: &TypeTable, k: Name) -> bool {
        match (self, k) {
            (Property::Any | Property::Argument(_), _) => true,
            (Property::Field(n), Name::Text(s)) => s == t.spelling(n),
            (Property::Item(i), Name::Text(s)) => crate::array_position(s, i),
            (Property::Element, Name::Text(s)) => crate::numeral(s),
            (Property::Index, Name::Text(_)) => true,
            (Property::Symbol(n), Name::Symbol(m)) => n == m,
            (Property::AnySymbol, Name::Symbol(_)) => true,
            _ => false,
        }
    }
    pub(crate) open spec fn positions(self) -> bool {
        self is Any || self is Argument || self is Item || self is Element || self is Index
    }
    pub(crate) open spec fn wildcard(self) -> bool { self is Any || self is Argument || self is Index || self is AnySymbol }
}
pub(crate) open spec fn canonical(k: Property) -> Property { if k is Argument { Property::Any } else { k } }
pub(crate) proof fn projection(t: &TypeTable, k: Property, name: Name)
    ensures k.names(t, name) ==> canonical(k).names(t, name), !(canonical(k) is Argument), !(k is Argument) ==> canonical(k) == k,
{}
pub(crate) proof fn wildcards(t: &TypeTable, k: Property)
    requires k.wildcard(),
    ensures (forall |s: Seq<u8>| k.names(t, Name::Text(s))) || (forall |n: NameId| k.names(t, Name::Symbol(n))),
{}
pub(crate) open spec fn anonymous(s: Selector) -> bool {
    match s { Selector::Member(_, k) | Selector::Own(_, k) | Selector::Enumerated(_, k) => k.wildcard(), _ => false }
}
pub(crate) open spec fn meets(t: &TypeTable, a: Property, b: Property) -> bool {
    exists |k: Name| #[trigger] a.names(t, k) && b.names(t, k)
}
pub(crate) open spec fn overlap(t: &TypeTable, a: Property, b: Property) -> bool {
    meets(t, a, b) || (a.positions() && b.positions() && !(a is Item && b is Item && a != b))
}
    pub(crate) broadcast proof fn shared_name(t: &TypeTable, a: Property, b: Property)
        ensures
            a matches Property::Field(n) && b.names(t, Name::Text(t.spelling(n))) ==> #[trigger] meets(t, a, b),
            b matches Property::Field(n) && a.names(t, Name::Text(t.spelling(n))) ==> meets(t, a, b),
            a matches Property::Symbol(n) && b.names(t, Name::Symbol(n)) ==> meets(t, a, b),
            b matches Property::Symbol(n) && a.names(t, Name::Symbol(n)) ==> meets(t, a, b),
            a.names(t, Name::Symbol(NameId(0))) && b.names(t, Name::Symbol(NameId(0))) ==> meets(t, a, b),
    {
        if let Property::Field(n) = a { assert(a.names(t, Name::Text(t.spelling(n)))); }
        if let Property::Symbol(n) = a { assert(a.names(t, Name::Symbol(n))); }
    }
}
pub(crate) use naming::{Name, anonymous, canonical, meets, overlap};

pub(super) open spec fn sees(t: &TypeTable, query: Selector, stored: Selector) -> bool {
    use Selector::*;
    match (stored, query) {
        (_, Has(q)) => stored is Prototype || (stored matches Member(_, k) && overlap(t, k, q)),
        (_, Holes) => stored matches Absent(k) && overlap(t, k, Property::Element),
        (Reentry | Member(..), Enumerated(..)) | (Reentry, Member(Part::Data, _) | Own(Part::Data, _)) => true,
        (Member(x, k), Member(y, q) | Own(y, q)) => x == y && overlap(t, k, q),
        (Absent(k), Member(Part::Data, Property::Field(n))) | (Member(Part::Data, Property::Field(n)), Absent(k)) => overlap(t, k, Property::Field(n)),
        _ => stored == query,
    }
}
/// The key converts to the name. An object can convert to any name.
pub(super) open spec fn spells(v: Content, k: Name) -> bool {
    match v { Content::Symbol(_) => k is Symbol, Content::String(s) => k == Name::Text(crate::adapters::text(s)), Content::Number(_) => k matches Name::Text(s) && crate::numeral(s), _ => k is Text || identified(v) }
}
/// The key names every member that an access with a value of the type can reach.
pub(super) open spec fn names_all(t: &TypeTable, ty: Ty, key: Property) -> bool {
    forall |v: Content, k: Name| #![trigger admits(ty, v), key.names(t, k)] admits(ty, v) && spells(v, k) ==> key.names(t, k)
}
/// The write can change what a read of the member of the object gives.
pub(super) open spec fn changes(t: &TypeTable, write: Write, base: OriginId, member: Property) -> bool {
    match write {
        Write::Reentry => true,
        Write::Property(target, key) => (target matches Some(o) ==> o == base) && overlap(t, key, member),
        _ => false,
    }
}
/// A write under the selector can change what a read of the member gives.
pub(super) open spec fn alters(t: &TypeTable, stored: Selector, member: Property) -> bool {
    match stored { Selector::Reentry | Selector::Prototype => true, Selector::Member(_, k) | Selector::Absent(k) => overlap(t, k, member), _ => false }
}
/// Every member that the write alters is reported. Without a target, it alters any object.
pub(super) open spec fn reports(t: &TypeTable, stored: Selector, target: Option<OriginId>, out: Option<Write>) -> bool {
    forall |base: OriginId, name: NameId| #![trigger changes(t, out->0, base, Property::Field(name))]
        (target is None || target == Some(base)) && alters(t, stored, Property::Field(name)) ==> out is Some && changes(t, out->0, base, Property::Field(name))
}
/// The arguments before the first array spread.
pub(super) open spec fn fixed<T>(args: Seq<T>, spread: Option<usize>) -> Seq<T> { match spread { Some(i) if i < args.len() => args.take(i as int), _ => args } }
/// The key covers every name that the caller can pass for it. It names a parameter of the caller only if the caller
/// passes that one on.
pub(super) open spec fn imported(t: &TypeTable, args: Seq<Value>, key: Property, out: Property) -> bool {
    match key {
        Property::Argument(i) if i < args.len() => names_all(t, args[i as int].ty, out) && (out matches Property::Argument(j) ==> args[i as int].origin == Provenance::Parameter(j)),
        Property::Argument(_) => out == Property::Any,
        _ => out == key,
    }
}
/// The selector is the same except for its key.
pub(super) open spec fn rekeyed(t: &TypeTable, args: Seq<Value>, s: Selector, out: Selector) -> bool {
    use Selector::*;
    match (s, out) {
        (Member(p, k), Member(q, x)) | (Own(p, k), Own(q, x)) | (Enumerated(p, k), Enumerated(q, x)) => p == q && imported(t, args, k, x),
        (Absent(k), Absent(x)) | (Reconfigured(k), Reconfigured(x)) => imported(t, args, k, x),
        _ => s.stored_key() is None && out == s,
    }
}
mod passing {
use super::*;
pub(super) broadcast proof fn one_kind(t: &TypeTable, ty: Ty, v: Content)
    requires #[trigger] admits(ty, v),
    ensures match #[trigger] t.look(ty) { TyKind::Literal(a) => v == Content::String(a), TyKind::Symbol => v is Symbol, TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_) => v is Number, _ => true },
{
    broadcast use { crate::adapters::follows, crate::form::laws::alone };
}
}
mod contents {
use super::*;
/// An object as a program can observe it. A plain member is a value that can be written, listed and deleted.
ghost struct Observed { members: spec_fn(Name) -> Option<Own>, inherits: bool, extensible: bool }
ghost enum Own { Plain, Fixed, Accessor }
/// The name is one of the first `n` items.
pub(crate) open spec fn item(k: Name, n: nat) -> bool { k matches Name::Text(s) && exists |i: u32| i < n && #[trigger] crate::array_position(s, i) }
pub(crate) open spec fn touches(t: &TypeTable, key: Property, k: Name) -> bool { key.names(t, k) || key is Element && item(k, u32::MAX as nat) }
impl Observed {
    /// The object is `n` items, or entries without `n`.
    spec fn fits(self, n: Option<nat>) -> bool {
        &&& !self.inherits && forall |k: Name| #[trigger] self.own(k) is Some ==> self.own(k) == Some(Own::Plain) && k is Text
        &&& match n { Some(n) => forall |k: Name| (#[trigger] self.own(k) is Some) == item(k, n), None => self.extensible }
    }
    spec fn own(self, k: Name) -> Option<Own> { (self.members)(k) }
    spec fn with(self, name: Name, own: Option<Own>) -> Self { Observed { members: |k: Name| if k == name { own } else { self.own(k) }, ..self } }
    /// The write can turn the object into `after`.
    spec fn becomes(self, t: &TypeTable, write: Selector, after: Self) -> bool {
        match write {
            Selector::Member(Part::Data, key) => exists |k: Name| #[trigger] touches(t, key, k) && after == self.with(k, Some(Own::Plain)),
            Selector::Member(_, key) => exists |k: Name| #[trigger] touches(t, key, k) && after == self.with(k, Some(Own::Accessor)),
            Selector::Reconfigured(key) => exists |k: Name, own: Own| touches(t, key, k) && after == #[trigger] self.with(k, Some(own)),
            Selector::Absent(key) => exists |k: Name| #[trigger] touches(t, key, k) && after == self.with(k, None),
            Selector::Prototype => after == (Observed { inherits: after.inherits, ..self }),
            Selector::Integrity => after == (Observed { extensible: after.extensible, ..self }),
            _ => after == self,
        }
    }
}
/// Whatever the write leaves is still `n` items, or entries without `n`.
pub(crate) closed spec fn kept(t: &TypeTable, write: Selector, n: Option<nat>) -> bool {
    forall |before: Observed, after: Observed| before.fits(n) && #[trigger] before.becomes(t, write, after) ==> after.fits(n)
}
pub(crate) open spec fn inhabited(t: &TypeTable, key: Property) -> bool { exists |k: Name| #[trigger] touches(t, key, k) }
pub(crate) open spec fn confined(t: &TypeTable, key: Property, n: nat) -> bool { forall |k: Name| #[trigger] touches(t, key, k) ==> item(k, n) }
pub(crate) open spec fn misses(t: &TypeTable, key: Property, n: nat) -> bool { forall |k: Name| #[trigger] touches(t, key, k) ==> !item(k, n) }
/// No list needs another storage after the write.
pub(crate) open spec fn uniform(t: &TypeTable, write: Selector) -> bool { forall |n: nat| #[trigger] kept(t, write, Some(n)) }
pub(crate) broadcast proof fn longest(t: &TypeTable, write: Selector) ensures #[trigger] uniform(t, write) ==> kept(t, write, Some(u32::MAX as nat)) {}
/// The key of the write names something.
pub(crate) open spec fn addresses(t: &TypeTable, write: Selector) -> bool {
    match write { Selector::Member(_, key) | Selector::Reconfigured(key) | Selector::Absent(key) => inhabited(t, key), _ => true }
}
pub(crate) open spec fn keeping(t: &TypeTable, write: Selector, n: Option<nat>) -> bool {
    match write {
        Selector::Member(Part::Data, key) => match n { Some(n) => confined(t, key, n), None => !overlap(t, key, Property::AnySymbol) },
        Selector::Member(..) | Selector::Reconfigured(_) | Selector::Prototype => false,
        Selector::Integrity => n is Some,
        Selector::Absent(key) => n matches Some(n) ==> misses(t, key, n),
        _ => true,
    }
}
pub(crate) broadcast proof fn keeps_what_fits(t: &TypeTable, write: Selector, n: Option<nat>)
    ensures keeping(t, write, n) ==> #[trigger] kept(t, write, n), kept(t, write, n) && addresses(t, write) ==> keeping(t, write, n),
{
    let full = Observed { members: |k: Name| if item(k, n.unwrap_or(0)) { Some(Own::Plain) } else { None }, inherits: false, extensible: true };
    assert(full.fits(n));
    if addresses(t, write) && !keeping(t, write, n) {
        match write {
            Selector::Member(Part::Data, key) => {
                if n is None { let k = choose |k: Name| #[trigger] key.names(t, k) && Property::AnySymbol.names(t, k); assert(touches(t, key, k)); }
                let k = choose |k: Name| #[trigger] touches(t, key, k) && if n is Some { !item(k, n->0) } else { k is Symbol };
                let after = full.with(k, Some(Own::Plain));
                assert(full.becomes(t, write, after) && after.own(k) is Some);
            },
            Selector::Member(_, key) | Selector::Reconfigured(key) => {
                let k = choose |k: Name| #[trigger] touches(t, key, k);
                let after = full.with(k, Some(Own::Accessor));
                assert(full.becomes(t, write, after) && after.own(k) == Some(Own::Accessor));
            },
            Selector::Absent(key) => {
                let k = choose |k: Name| #[trigger] touches(t, key, k) && item(k, n->0);
                let after = full.with(k, None);
                assert(full.becomes(t, write, after) && after.own(k) is None);
            },
            Selector::Prototype => assert(full.becomes(t, write, Observed { inherits: true, ..full })),
            _ => assert(full.becomes(t, write, Observed { extensible: false, ..full })),
        }
    }
}
pub(crate) broadcast proof fn confines(t: &TypeTable, key: Property, n: nat)
    ensures inhabited(t, key) && n < u32::MAX ==> #[trigger] confined(t, key, n) == match key {
        Property::Field(name) => item(Name::Text(t.spelling(name)), n),
        Property::Item(i) => i < n,
        _ => false,
    },
{
    broadcast use crate::index::positions_are_unique;
    let next = Name::Text(crate::index::decimal(n));
    assert(crate::array_position(next->Text_0, n as u32) || n >= u32::MAX);
    if key.positions() && !(key is Item) && n < u32::MAX { assert(item(next, u32::MAX as nat)); assert(touches(t, key, next)); }
    if let Property::Field(name) = key { assert(touches(t, key, Name::Text(t.spelling(name)))); }
}
pub(crate) broadcast proof fn reaches_items(t: &TypeTable, key: Property)
    ensures inhabited(t, key) ==> !(#[trigger] misses(t, key, u32::MAX as nat)) == match key {
        Property::Field(name) => item(Name::Text(t.spelling(name)), u32::MAX as nat),
        Property::Symbol(_) | Property::AnySymbol => false,
        _ => true,
    },
{
    broadcast use crate::index::positions_are_unique;
    let first = Name::Text(crate::index::decimal(0));
    assert(crate::array_position(first->Text_0, 0));
    if key.positions() && !(key is Item) { assert(item(first, u32::MAX as nat)); assert(touches(t, key, first)); }
    if let Property::Field(name) = key { assert(touches(t, key, Name::Text(t.spelling(name)))); }
}
}
use contents::{addresses, confined, inhabited, kept, misses, uniform};
/// The layout holds what the write leaves. A dictionary with a dynamic slot is a dynamic object.
pub(super) open spec fn keeps(t: &TypeTable, layout: Layout, write: Selector) -> bool {
    match layout {
        Layout::Tuple(slots) => kept(t, write, Some(items(slots).len())),
        Layout::Dictionary(item) => item == Ty::DYNAMIC || kept(t, write, None),
        _ => true,
    }
}
/// The runtime stores the write through its view of the layout, which only reads the items of a tuple.
pub(super) open spec fn viewed(t: &TypeTable, layout: Layout, write: Selector) -> bool {
    layout is Tuple && write is Member ==> !addresses(t, write)
}
/// The object needs no other storage. A deletion or a change of attributes can treat all tuples alike.
pub(super) open spec fn spares(t: &TypeTable, layout: Layout, write: Selector) -> bool {
    addresses(t, write) && keeps(t, layout, write) && (layout is Tuple && !(write is Member) ==> uniform(t, write))
}
pub(super) closed spec fn member(set: OriginSetId, id: OriginId) -> bool { arbitrary() }
/// An object that no origin names is `None`.
pub(super) open spec fn lists(origin: Provenance, object: Option<OriginId>) -> bool {
    match (origin, object) {
        (Provenance::Known(Members::One(id)) | Provenance::Open(Members::One(id)), Some(o)) => id == o,
        (Provenance::Known(Members::Set(set)) | Provenance::Open(Members::Set(set)), Some(o)) => member(set, o),
        _ => false,
    }
}
pub(super) open spec fn may_be(origin: Provenance, object: Option<OriginId>) -> bool { origin is Open || lists(origin, object) }
pub(super) open spec fn compact(layout: Layout) -> bool { layout matches Layout::Tuple(slots) ==> items(slots).len() < u32::MAX }
impl Needs {
    pub(super) closed spec fn met(self, layout: Layout) -> bool {
        match layout {
            Layout::Tuple(slots) => self.length <= items(slots).len(),
            Layout::Dictionary(item) => item == Ty::DYNAMIC || !self.properties,
            _ => true,
        }
    }
}
pub(super) open spec fn keyed(q: Selector) -> bool {
    q matches Selector::Member(_, Property::Field(_)) || q matches Selector::Own(_, Property::Field(_))
}
pub(super) open spec fn indexed(q: Selector, stored: Selector) -> bool {
    match (stored, q) {
        (Selector::Member(x, k), Selector::Member(y, n) | Selector::Own(y, n)) => x == y && k == n,
        (Selector::Absent(k), Selector::Member(Part::Data, n)) => k == n,
        _ => false,
    }
}

type Row = (Selector, LocId);
#[verifier::prophetic]
pub(super) open spec fn finite<I: Iterator>(it: I) -> bool { it.obeys_prophetic_iter_laws() && it.decrease().is_some() }

pub(super) open spec fn disturbs(t: &TypeTable, field: Property, stored: Selector) -> bool {
    match stored {
        Selector::Member(_, k) | Selector::Absent(k) | Selector::Reconfigured(k) => overlap(t, k, field),
        Selector::Prototype | Selector::Integrity | Selector::Reentry => true,
        _ => false,
    }
}
spec fn sole(t: &TypeTable, field: Property, rows: Seq<Row>, slot: Option<LocId>) -> bool {
    let exact = Selector::Member(Part::Data, field);
    &&& !rows.any(|r: Row| disturbs(t, field, r.0) && r.0 != exact)
    &&& match slot { Some(id) => rows.any(|r: Row| r == (exact, id)), None => !rows.any(|r: Row| r.0 == exact) }
}
pub(super) closed spec fn exclusive(t: &TypeTable, field: Property, rows: Seq<Row>, out: Option<LocId>) -> bool {
    let exact = Selector::Member(Part::Data, field);
    sole(t, field, rows, out) || (out.is_none() && rows.any(|r: Row| disturbs(t, field, r.0) && r.0 != exact))
}

spec fn seen(t: &TypeTable, key: Selector, rows: Seq<Row>) -> bool { rows.any(|r: Row| sees(t, key, r.0)) }
spec fn named(t: &TypeTable, residual: bool, key: Selector, rows: Seq<Row>) -> bool {
    rows.any(|r: Row| sees(t, key, r.0) && !(residual && anonymous(r.0)))
}
spec fn scanned(t: &TypeTable, residual: bool, key: Selector, rows: Seq<Row>, opaque: bool) -> bool {
    opaque == seen(t, key, rows) && !named(t, residual, key, rows)
}

spec fn conflict(t: &TypeTable, kind: Change, q: Property) -> spec_fn(Edit) -> bool { |e: Edit| covers(e.0, kind) && overlap(t, e.1, q) }
spec fn matched(t: &TypeTable, row: Seq<Edit>, kind: Change, q: Property) -> bool { row.any(conflict(t, kind, q)) }

mod receivers {
use super::*;
pub(crate) open spec fn covers(change: Change, asked: Change) -> bool { change == asked || change is Prototype && asked is Indirect || (change is Prototype || change is Indirect) && asked is Record }
/// The change that a write makes through a receiver of one of the types.
pub(crate) open spec fn through(t: &TypeTable, receivers: Seq<Ty>) -> Change { if exists |i: int| 0 <= i < receivers.len() && can_be(t, #[trigger] receivers[i], false) { Change::Indirect } else { Change::Record } }
/// A write makes the change on an object that can have the type.
pub(crate) open spec fn touches(t: &TypeTable, ty: Ty, change: Change) -> bool {
    exists |w: Seq<Ty>, i: int| 0 <= i < w.len() && meet(t, #[trigger] w[i], ty) && change == through(t, w)
}
pub(crate) broadcast proof fn records_stay_apart(t: &TypeTable, ty: Ty, change: Change)
    requires #[trigger] touches(t, ty, change),
    ensures covers(change, if can_be(t, ty, true) { Change::Record } else { Change::Indirect }),
{}
}
pub(crate) use receivers::{covers, through, touches};
pub(super) closed spec fn written(t: &TypeTable, receivers: Seq<Ty>, field: Selector, native: bool) -> Option<Edit> {
    match field { Selector::Member(_, k) => Some((through(t, receivers), k)), Selector::Prototype => Some((if native { Change::Prototype } else { Change::Indirect }, Property::Any)), _ => None }
}
spec fn answers(t: &TypeTable, e: Edit, probe: Probe) -> bool { probe.asked() matches Some(q) && covers(e.0, q.0) && overlap(t, e.1, q.1) }
/// A guest write after which a built-in member no longer answers.
spec fn hides(t: &TypeTable, ty: Ty, e: Edit, member: Option<NameId>) -> bool {
    e == (Change::Prototype, Property::Any) || touches(t, ty, e.0) && (member matches Some(n) && overlap(t, e.1, Property::Field(n)))
}
/// Denying the question rules out every write that hides the member. Dynamic code changes only objects that it can reach.
pub(super) closed spec fn guards(t: &TypeTable, ty: Ty, reached: bool, member: Option<NameId>, out: Option<Probe>) -> bool {
    &&& out is Some == reached
    &&& out matches Some(p) ==> {
        &&& forall |e: Edit| #[trigger] hides(t, ty, e, member) ==> answers(t, e, p)
        &&& member is None ==> p is Prototype
    }
}
/// Denying the question rules out every write that puts the member on a value of the type.
pub(super) closed spec fn guards_protocol(t: &TypeTable, ty: Ty, key: Property, out: Option<Probe>) -> bool {
    (exists |v: Content| #[trigger] admits(ty, v) && identified(v)) ==>
        out is Some && forall |e: Edit| #[trigger] touches(t, ty, e.0) && overlap(t, e.1, key) ==> answers(t, e, out->0)
}
spec fn answerable(q: Edit) -> bool { q.1 is Field || q.1 is Symbol || q.0 is Prototype }
/// The body can run without a call edge.
pub(super) closed spec fn detached(body: Body) -> bool { body.invocation.dispatched() || body.constructor || body.hosted }
/// Whether another body can read what this body writes.
spec fn shared(site: Body, base: Provenance) -> bool { !site.invocation.native(site.runtime) && !(base matches Provenance::Known(m) && m is Empty) }
/// No call edge carries the changes of an object to the body that reads it.
pub(super) closed spec fn unreported(reader: Body, exposed: bool, symbolic: bool) -> bool { exposed || symbolic && detached(reader) }

impl Changes {
    spec fn row(self, i: int) -> Seq<Edit> { if i < self.0@.len() { self.0@[i]@ } else { seq![] } }
    spec fn stored(self, name: Option<NameId>) -> Seq<Edit> { self.row(Fact::Property(name).key().1 as int) }
    spec fn moment(self, subs: Subscriptions, jobs: Set<Reader>, ran: Set<Reader>) -> Moment<Edit> {
        Moment { ran, rows: |f: Fact| match f { Fact::Property(name) => self.stored(name), _ => seq![] }, subs, jobs }
    }
    pub(super) closed spec fn valid(self) -> bool {
        forall |i: int, j: int| 0 <= i < self.0@.len() && 0 <= j < self.0@[i]@.len() ==> {
            let p = (#[trigger] self.0@[i]@[j]).1;
            Fact::Property(p.bucket()).key().1 == i && canonical(p) == p
        }
    }
    spec fn known(self, t: &TypeTable, kind: Change, q: Property, name: Option<NameId>) -> bool {
        matched(t, self.stored(name), kind, q)
    }
    pub(super) closed spec fn observed(self, t: &TypeTable, kind: Change, q: Property, a: Subscriptions, b: Subscriptions, owner: InstanceId, out: bool) -> bool {
        &&& b.ready() && b.active_site == a.active_site && b.cache == a.cache
        &&& forall |f: Fact, r: Reader| #[trigger] a.readers(f).contains(r) ==> b.readers(f).contains(r)
        &&& if answerable((kind, q)) {
            &&& out == (self.known(t, kind, q, None) || self.known(t, kind, q, q.bucket()))
            &&& !out ==> self.awaits(q, b, a.current(owner))
        } else { out }
    }
    spec fn awaits(self, q: Property, b: Subscriptions, r: Reader) -> bool {
        b.readers(Fact::Property(None)).contains(r) && b.readers(Fact::Property(q.bucket())).contains(r)
    }
    pub(super) closed spec fn recorded(self, z: Self, kind: Change, key: Property, a: Subscriptions, b: Subscriptions, p: Set<Reader>, q: Set<Reader>) -> bool {
        let f = Fact::Property(key.bucket());
        &&& z.valid() && a.published(b, f, self.stored(key.bucket()), z.stored(key.bucket()), (kind, canonical(key)), p, q)
        &&& forall |n: Option<NameId>| n != key.bucket() ==> #[trigger] z.stored(n) == self.stored(n)
    }
    pub(super) closed spec fn installed(self, z: Self, site: Body, base: Provenance, change: Option<Edit>, a: Subscriptions, b: Subscriptions, p: Set<Reader>, q: Set<Reader>) -> bool {
        match change { Some(edit) if shared(site, base) => self.recorded(z, edit.0, edit.1, a, b, p, q), _ => z == self && a == b && p == q }
    }
    pub(super) closed spec fn probed(self, t: &TypeTable, reader: InstanceId, residual: bool, probe: Probe, rows: Seq<Row>,
        a: Subscriptions, b: Subscriptions, out: Option<CallProbe>) -> bool {
        &&& (out == Some(CallProbe::Known)) == named(t, residual, probe.selector(), rows)
        &&& match probe.asked() {
            Some((kind, name)) if residual && !seen(t, probe.selector(), rows) => self.observed(t, kind, name, a, b, reader, out.is_some()),
            _ => a == b && out.is_some() == seen(t, probe.selector(), rows),
        }
    }
}

proof fn records_publish(c: Changes, z: Changes, kind: Change, key: Property, a: Subscriptions, b: Subscriptions, p: Set<Reader>, q: Set<Reader>, ran: Set<Reader>)
    requires c.recorded(z, kind, key, a, b, p, q),
    ensures c.moment(a, p, ran).precedes(z.moment(b, q, ran)), z.stored(key.bucket()).contains((kind, canonical(key))),
{
    let (m, n) = (c.moment(a, p, ran), z.moment(b, q, ran));
    let f = Fact::Property(key.bucket());
    assert forall |g: Fact| g != f implies #[trigger] (n.rows)(g) == (m.rows)(g) by { if let Fact::Property(name) = g { assert(z.stored(name) == c.stored(name)); } }
    assert(m.publishes(n, f, (kind, canonical(key))));
}

/// A reader that was denied a question and lives on runs again, at the latest once any guest write answers it. Between
/// the two, the solver can run and retire readers in any order.
proof fn denials_last(t: &TypeTable, body: Body, exposed: bool, symbolic: bool, c: Changes, d: Changes, z: Changes, h: Seq<Moment<Edit>>, rows: Seq<Row>, probe: Probe, owner: InstanceId,
    site: Body, base: Provenance, receivers: Seq<Ty>, native: bool, field: Selector, a: Subscriptions, s: Subscriptions, b: Subscriptions, p: Set<Reader>, w: Set<Reader>)
    requires
        probe.asked() matches Some(q) && answerable(q), unreported(body, exposed, symbolic), c.probed(t, owner, unreported(body, exposed, symbolic), probe, rows, a, h[0].subs, None),
        history(h), h[0] == c.moment(h[0].subs, h[0].jobs, set![]), h.last() == d.moment(s, p, h.last().ran),
        d.installed(z, site, base, written(t, receivers, field, native), s, b, p, w), shared(site, base),
        written(t, receivers, field, native) matches Some(k) && answers(t, (k.0, canonical(k.1)), probe),
    ensures w.contains(a.current(owner)) || h.last().ran.contains(a.current(owner)),
{
    let ((kind, q), (change, k)) = (probe.asked().unwrap(), written(t, receivers, field, native).unwrap());
    let (r, e) = (a.current(owner), (change, canonical(k)));
    let facts = set![Fact::Property(None), Fact::Property(q.bucket())];
    let ran = h.last().ran;
    records_publish(d, z, change, k, s, b, p, w, ran);
    let g = h.push(z.moment(b, w, ran));
    assert forall |i: int| 0 <= i < g.len() - 1 implies #[trigger] g[i].precedes(g[i + 1]) by { if i < h.len() - 1 { assert(h[i].precedes(h[i + 1])); } }
    reads_stay_current(g, r, facts);
    let row = z.stored(k.bucket());
    assert(conflict(t, kind, q)(row[row.index_of(e)]));
    if !w.contains(r) && !ran.contains(r) {
        assert(facts.contains(Fact::Property(k.bucket())));
    }
}
}
