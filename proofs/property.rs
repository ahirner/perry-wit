verus! {
broadcast use { naming::shared_name, crate::adapters::interned, crate::subscriptions::ordering::fact_unique, vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_any_succ, crate::law::any_here, Seq::<_>::lemma_take_len };
use crate::Reader;

mod naming {
use super::*;
pub(crate) enum Name { Text(Seq<u8>), Symbol(NameId) }

impl Property {
    pub(crate) open spec fn names(self, t: &TypeTable, k: Name) -> bool {
        match (self, k) {
            (Property::Any | Property::Argument(_), _) => true,
            (Property::Field(n), Name::Text(s)) => s == t.spelling(n),
            (Property::Item(i), Name::Text(s)) => crate::array_position(s) == Some(i),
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
spec fn reentered(rows: Seq<Row>) -> bool { rows.any(|r: Row| r.0 == Selector::Reentry) }
spec fn scanned(t: &TypeTable, residual: bool, key: Selector, rows: Seq<Row>, opaque: bool, reentry: bool) -> bool {
    opaque == seen(t, key, rows) && !named(t, residual, key, rows) && reentry == reentered(rows)
}

spec fn conflict(t: &TypeTable, kind: Change, q: Property) -> spec_fn(Edit) -> bool { |e: Edit| kind == e.0 && overlap(t, e.1, q) }
spec fn matched(t: &TypeTable, row: Seq<Edit>, kind: Change, q: Property) -> bool { row.any(conflict(t, kind, q)) }

impl Changes {
    spec fn row(self, i: int) -> Seq<Edit> { if i < self.0@.len() { self.0@[i]@ } else { seq![] } }
    spec fn stored(self, name: Option<NameId>) -> Seq<Edit> { self.row(Fact::Property(name).key().1 as int) }
    spec fn holds(self, e: Edit) -> bool { self.stored(e.1.bucket()).contains(e) }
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
        &&& if q is Field || q is Symbol {
            &&& out == (self.known(t, kind, q, None) || self.known(t, kind, q, q.bucket()))
            &&& !out ==> self.awaits(q, b, a.current(owner))
        } else { out }
    }
    spec fn awaits(self, q: Property, b: Subscriptions, r: Reader) -> bool {
        b.readers(Fact::Property(None)).contains(r) && b.readers(Fact::Property(q.bucket())).contains(r)
    }
    pub(super) closed spec fn recorded(self, z: Self, kind: Change, key: Property, a: Subscriptions, b: Subscriptions, p: Set<Reader>, q: Set<Reader>) -> bool {
        let e = (kind, canonical(key));
        &&& z.valid() && b.ready() && forall |x: Edit| #[trigger] z.holds(x) <==> self.holds(x) || x == e
        &&& if self.holds(e) { a == b && p == q } else { a.announced(b, Fact::Property(key.bucket()), None, p, q, true) }
    }
    pub(super) closed spec fn installed(self, z: Self, site: Writer, base: Provenance, local: Option<OriginId>, field: Selector,
        a: Subscriptions, b: Subscriptions, p: Set<Reader>, q: Set<Reader>) -> bool {
        let key = match field { Selector::Member(_, k) => Some(k), Selector::Prototype => Some(Property::Any), _ => None };
        let boxed = site.invocation.dispatched() || site.constructor;
        let escapes = base is Open || (base matches Provenance::Known(m) && !(m is Empty) && local.is_none() && boxed);
        if key.is_some() && escapes && !site.invocation.native(site.runtime) {
            self.recorded(z, Change::Indirect, key.unwrap(), a, b, p, q)
        } else { z == self && a == b && p == q }
    }
    pub(super) closed spec fn probed(self, t: &TypeTable, reader: InstanceId, residual: bool, key: Selector, rows: Seq<Row>,
        a: Subscriptions, b: Subscriptions, out: Option<CallProbe>) -> bool {
        &&& (out == Some(CallProbe::Known)) == named(t, residual, key, rows)
        &&& match key {
            Selector::Has(name) if residual && reentered(rows) && !seen(t, key, rows) => self.observed(t, Change::Indirect, name, a, b, reader, out.is_some()),
            _ => a == b && out.is_some() == seen(t, key, rows),
        }
    }
}

proof fn installations_are_seen(t: &TypeTable, c: Changes, kind: Change, p: Property, q: Property)
    requires c.valid(), c.holds((kind, p)), overlap(t, p, q),
    ensures q.bucket().is_some() ==> c.known(t, kind, q, None) || c.known(t, kind, q, q.bucket()),
{
    let s = c.stored(p.bucket());
    assert(conflict(t, kind, q)(s[s.index_of((kind, p))]));
}

proof fn installation_wakes(t: &TypeTable, c: Changes, z: Changes, kind: Change, k: Property, q: Property, owner: InstanceId,
    s0: Subscriptions, s1: Subscriptions, s2: Subscriptions, p1: Set<Reader>, p2: Set<Reader>)
    requires c.valid(), c.observed(t, kind, q, s0, s1, owner, false), c.recorded(z, kind, k, s1, s2, p1, p2), overlap(t, canonical(k), q),
    ensures p2.contains(s0.current(owner)), z.holds((kind, canonical(k))),
{
    if c.holds((kind, canonical(k))) { installations_are_seen(t, c, kind, canonical(k), q); }
}
}
