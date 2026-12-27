verus! {
broadcast use { entries::exceeding, naming::shared_name, naming::lengthening, crate::adapters::interned, crate::index::positions_are_unique, crate::subscriptions::ordering::fact_unique, vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_any_succ, crate::law::any_here, Seq::<_>::lemma_take_len };
use crate::{Reader, adapters::items, subscriptions::{Moment, history, reads_stay_current}};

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
/// A write under a name of the key can change the length of a list of `n` items.
pub(crate) open spec fn lengthens(t: &TypeTable, key: Property, n: u32) -> bool {
    key.names(t, Name::Text(crate::length_key())) || exists |i: u32| n <= i && #[trigger] overlap(t, key, Property::Item(i))
}
    pub(crate) broadcast proof fn lengthening(t: &TypeTable, key: Property, n: u32)
        ensures #[trigger] lengthens(t, key, n) == match key {
            Property::Field(name) => { let (s, i) = (t.spelling(name), crate::index::read(t.spelling(name)) as u32); s == crate::length_key() || crate::array_position(s, i) && n <= i },
            Property::Item(i) => n <= i,
            Property::Symbol(_) | Property::AnySymbol => false,
            _ => true,
        },
    {
        broadcast use crate::index::positions_are_unique;
        match key {
            Property::Field(name) => {
                let (s, i) = (t.spelling(name), crate::index::read(t.spelling(name)) as u32);
                if crate::array_position(s, i) { shared_name(t, key, Property::Item(i)); assert(overlap(t, key, Property::Item(i))); }
                assert forall |j: u32| #[trigger] overlap(t, key, Property::Item(j)) implies crate::array_position(s, j) && j == i by {
                    let k = choose |k: Name| #[trigger] key.names(t, k) && Property::Item(j).names(t, k);
                }
            },
            Property::Item(i) => {
                assert(overlap(t, key, key));
            },
            Property::Symbol(_) | Property::AnySymbol => {},
            _ => assert(overlap(t, key, Property::Item(u32::MAX))),
        }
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
pub(crate) use naming::{Name, anonymous, canonical, lengthens, meets, overlap};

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
/// The write can change the length of a list of `n` items or leave a hole in it.
pub(super) open spec fn reshapes(t: &TypeTable, write: Selector, n: u32) -> bool {
    match write {
        Selector::Member(_, k) => lengthens(t, k, n),
        Selector::Absent(k) | Selector::Reconfigured(k) => lengthens(t, k, n) || overlap(t, k, Property::Element),
        _ => false,
    }
}
mod entries {
use super::*;
/// An object as a program can observe it. A plain member is a value that can be written, listed and deleted.
ghost struct Observed { members: Map<Name, Own>, inherits: bool, extensible: bool }
ghost enum Own { Plain, Fixed, Accessor }
impl Observed {
    /// The object holds what the entries of a dictionary can hold: plain values under text keys.
    spec fn lists_entries(self) -> bool {
        self.extensible && !self.inherits && forall |k: Name| #[trigger] self.members.dom().contains(k) ==> k is Text && self.members[k] is Plain
    }
    spec fn with(self, name: Name, own: Own) -> Self { Observed { members: self.members.insert(name, own), ..self } }
    /// The write can turn the object into `after`.
    spec fn becomes(self, t: &TypeTable, write: Selector, after: Self) -> bool {
        match write {
            Selector::Member(Part::Data, key) => exists |k: Name| #[trigger] key.names(t, k) && after == self.with(k, Own::Plain),
            Selector::Member(_, key) => exists |k: Name| #[trigger] key.names(t, k) && after == self.with(k, Own::Accessor),
            Selector::Reconfigured(key) => exists |k: Name, own: Own| key.names(t, k) && after == #[trigger] self.with(k, own),
            Selector::Absent(key) => exists |k: Name| #[trigger] key.names(t, k) && after == (Observed { members: self.members.remove(k), ..self }),
            Selector::Prototype => after == (Observed { inherits: after.inherits, ..self }),
            Selector::Integrity => after.inherits == self.inherits && after.members.dom() == self.members.dom(),
            _ => after == self,
        }
    }
}
/// The write can leave a dictionary with more than plain values under text keys.
pub(crate) closed spec fn exceeds(t: &TypeTable, write: Selector) -> bool {
    exists |before: Observed, after: Observed| before.lists_entries() && #[trigger] before.becomes(t, write, after) && !after.lists_entries()
}
pub(crate) broadcast proof fn exceeding(t: &TypeTable, write: Selector)
    ensures
        #[trigger] exceeds(t, write) ==> !(write is Absent) && (write matches Selector::Member(Part::Data, key) ==> overlap(t, key, Property::AnySymbol)),
        addresses(t, write) ==> exceeds(t, write) == match write {
            Selector::Member(Part::Data, key) => overlap(t, key, Property::AnySymbol),
            Selector::Member(..) | Selector::Reconfigured(_) | Selector::Prototype | Selector::Integrity => true,
            _ => false,
        },
{
    let empty = Observed { members: Map::empty(), inherits: false, extensible: true };
    match write {
        Selector::Member(Part::Data, key) => if overlap(t, key, Property::AnySymbol) {
            let k = choose |k: Name| #[trigger] key.names(t, k) && Property::AnySymbol.names(t, k);
            assert(empty.with(k, Own::Plain).members.dom().contains(k));
            assert(empty.becomes(t, write, empty.with(k, Own::Plain)));
        },
        Selector::Member(_, key) | Selector::Reconfigured(key) => if addresses(t, write) {
            let k = choose |k: Name| #[trigger] key.names(t, k);
            assert(empty.with(k, Own::Accessor).members.dom().contains(k));
            assert(empty.becomes(t, write, empty.with(k, Own::Accessor)));
        },
        Selector::Prototype => assert(empty.becomes(t, write, Observed { inherits: true, ..empty })),
        Selector::Integrity => assert(empty.becomes(t, write, Observed { extensible: false, ..empty })),
        _ => {},
    }
}
/// The key of the write names something.
pub(crate) open spec fn addresses(t: &TypeTable, write: Selector) -> bool {
    match write { Selector::Member(_, key) | Selector::Reconfigured(key) => exists |k: Name| #[trigger] key.names(t, k), _ => true }
}
}
use entries::{addresses, exceeds};
/// The layout holds what the write leaves. A dictionary with a dynamic slot is a dynamic object.
pub(super) open spec fn keeps(t: &TypeTable, layout: Layout, write: Selector) -> bool {
    match layout {
        Layout::Tuple(slots) => !reshapes(t, write, items(slots).len() as u32),
        Layout::Dictionary(item) => item == Ty::DYNAMIC || !exceeds(t, write),
        _ => true,
    }
}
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

pub(super) open spec fn covers(change: Change, asked: Change) -> bool { change == asked || change is Prototype && asked is Indirect }
spec fn conflict(t: &TypeTable, kind: Change, q: Property) -> spec_fn(Edit) -> bool { |e: Edit| covers(e.0, kind) && overlap(t, e.1, q) }
spec fn matched(t: &TypeTable, row: Seq<Edit>, kind: Change, q: Property) -> bool { row.any(conflict(t, kind, q)) }

spec fn written(field: Selector, native: bool) -> Option<Edit> {
    match field { Selector::Member(_, k) => Some((Change::Indirect, k)), Selector::Prototype => Some((if native { Change::Prototype } else { Change::Indirect }, Property::Any)), _ => None }
}
spec fn asked(key: Selector) -> Option<Edit> {
    match key { Selector::Has(k) => Some((Change::Indirect, k)), Selector::Prototype => Some((Change::Prototype, Property::Any)), _ => None }
}
spec fn answers(t: &TypeTable, e: Edit, key: Selector) -> bool { asked(key) matches Some(q) && covers(e.0, q.0) && overlap(t, e.1, q.1) }
/// A guest write after which a built-in member no longer answers.
spec fn hides(t: &TypeTable, e: Edit, member: Option<NameId>) -> bool {
    e == (Change::Prototype, Property::Any) || e.0 is Indirect && (member matches Some(n) && overlap(t, e.1, Property::Field(n)))
}
/// Denying the question rules out every write that hides the member. Dynamic code changes only objects that it can reach.
pub(super) closed spec fn guards(reached: bool, member: Option<NameId>, out: Option<Probe>) -> bool {
    &&& out is Some == reached
    &&& out matches Some(p) ==> {
        &&& forall |t: &TypeTable, e: Edit| #[trigger] hides(t, e, member) ==> answers(t, e, p.selector())
        &&& member is None ==> p is Prototype
    }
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
    pub(super) closed spec fn installed(self, z: Self, site: Body, base: Provenance, native: bool, field: Selector,
        a: Subscriptions, b: Subscriptions, p: Set<Reader>, q: Set<Reader>) -> bool {
        if written(field, native).is_some() && shared(site, base) {
            self.recorded(z, written(field, native).unwrap().0, written(field, native).unwrap().1, a, b, p, q)
        } else { z == self && a == b && p == q }
    }
    pub(super) closed spec fn probed(self, t: &TypeTable, reader: InstanceId, residual: bool, key: Selector, rows: Seq<Row>,
        a: Subscriptions, b: Subscriptions, out: Option<CallProbe>) -> bool {
        &&& (out == Some(CallProbe::Known)) == named(t, residual, key, rows)
        &&& match asked(key) {
            Some((kind, name)) if residual && !seen(t, key, rows) => self.observed(t, kind, name, a, b, reader, out.is_some()),
            _ => a == b && out.is_some() == seen(t, key, rows),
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
proof fn denials_last(t: &TypeTable, body: Body, exposed: bool, symbolic: bool, c: Changes, d: Changes, z: Changes, h: Seq<Moment<Edit>>, rows: Seq<Row>, key: Selector, owner: InstanceId,
    site: Body, base: Provenance, native: bool, field: Selector, a: Subscriptions, s: Subscriptions, b: Subscriptions, p: Set<Reader>, w: Set<Reader>)
    requires
        asked(key) matches Some(q) && answerable(q), unreported(body, exposed, symbolic), c.probed(t, owner, unreported(body, exposed, symbolic), key, rows, a, h[0].subs, None),
        history(h), h[0] == c.moment(h[0].subs, h[0].jobs, set![]), h.last() == d.moment(s, p, h.last().ran),
        d.installed(z, site, base, native, field, s, b, p, w), shared(site, base),
        written(field, native) matches Some(k) && answers(t, (k.0, canonical(k.1)), key),
    ensures w.contains(a.current(owner)) || h.last().ran.contains(a.current(owner)),
{
    let ((kind, q), (change, k)) = (asked(key).unwrap(), written(field, native).unwrap());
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
