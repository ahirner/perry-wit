use crate::{Reader, records::RecordModel, subscriptions::{announced, current}};
use vstd::std_specs::cmp::PartialEqSpec;
verus! {
pub(super) open spec fn includes<T: RecordModel>(t: &T, key: Property, part: Property) -> bool {
    use Property::*;
    match key {
        Any | Argument(_) => true,
        Index => matches!(part, Field(_) | Item(_) | Element),
        AnySymbol => matches!(part, Symbol(_)),
        Element => match part {
            Field(name) => t.numeric_name(name),
            Item(_) => true,
            _ => false,
        },
        Field(name) => match (crate::decimal::index(t.spelling(name)), part) {
            (Some(i), Item(position)) => i as int == position,
            _ => false,
        },
        _ => false,
    }
}

pub(super) open spec fn intersects<T: RecordModel>(t: &T, a: Property, b: Property) -> bool {
    a == b || includes(t, a, b) || includes(t, b, a)
}

pub(super) open spec fn matches_slot<T: RecordModel>(t: &T, a: Selector, b: Selector) -> bool {
    use Selector::*;
    ||| a == b && !matches!(a, Has(_) | Holes)
    ||| match (a, b) {
        (Absent(k), Member(Data, Property::Field(n))) |
        (Member(Data, Property::Field(n)), Absent(k)) => intersects(t, k, Property::Field(n)),
        (Member(q, l) | Own(q, l), Member(p, k)) => p == q && intersects(t, k, l),
        (Enumerated(..), Member(..) | Reentry) | (Member(Data, _) | Own(Data, _), Reentry) => true,
        (Has(_), Prototype) => true,
        (Has(l), Member(_, k)) => intersects(t, k, l),
        (Holes, Absent(k)) => intersects(t, k, Property::Element),
        _ => false,
    }
}

pub(super) open spec fn address<N, H, F, C>(v: Value, r: Form<N, H, F, C>,
    number: bool, out: Option<Property>) -> bool {
    &&& out.is_none() <==> v.ty == Ty::BOTTOM
    &&& out matches Some(k) ==> if v.ty == Ty::STRING && v.origin is Parameter {
        v.origin matches Provenance::Parameter(i) && k == Property::Argument(i)
    } else if number && !(r matches Form::Object { index: Some(_), .. }) { k is Element }
    else if r is Object || r is ClassInst { k is Index } else { k is Any }
}

pub(super) open spec fn touched<T: RecordModel>(t: &T, row: Seq<Edit>, kind: Change, key: Property) -> bool {
    exists |i: int| 0 <= i < row.len() && #[trigger] row[i].0 == kind && intersects(t, row[i].1, key)
}

impl Property {
    pub(super) open spec fn channel(self) -> Option<NameId> {
        match self { Property::Field(n) | Property::Symbol(n) => Some(n), _ => None }
    }
}

pub(super) open spec fn erased(s: Selector) -> bool {
    match s {
        Selector::Member(_, k) | Selector::Own(_, k) | Selector::Enumerated(_, k) =>
            matches!(k, Property::Any | Property::Argument(_) | Property::Index | Property::AnySymbol),
        _ => false
    }
}

pub(super) open spec fn scan<T: RecordModel>(
    t: &T, target: Fact, key: Selector, rows: Seq<Candidate>) -> (bool, bool, bool) {
    (exists |i: int| 0 <= i < rows.len() && matches_slot(t, key, (#[trigger] rows[i]).0)
        && (!(target is Effects) || !erased(rows[i].0)),
     rows.any(|r: Candidate| matches_slot(t, key, r.0)),
     rows.any(|r: Candidate| r.0 == Selector::Reentry))
}

impl Changes {
    pub(super) closed spec fn probed<T: RecordModel, V, H>(self, t: &T, reader: InstanceId, target: Fact, key: Selector,
        rows: Seq<Candidate>, a: Subscriptions<V, H>, b: Subscriptions<V, H>, out: Option<CallProbe>) -> bool {
        let (known, hit, reentry) = scan(t, target, key, rows);
        if known { a == b && out == Some(CallProbe::Known) }
        else if hit { a == b && out == Some(CallProbe::Opaque) }
        else if target is Effects && reentry && key is Has {
            key matches Selector::Has(name) && self.observed(t, Change::Indirect, name, a, b, reader, out.is_some())
                && out != Some(CallProbe::Known)
        } else { a == b && out.is_none() }
    }

    pub(super) closed spec fn installed<V, H, B: Notify>(
        self, after: Self, site: Writer, base: Provenance, local: Option<OriginId>, field: Selector,
        a: Subscriptions<V, H>, b: Subscriptions<V, H>, before: B, jobs: B) -> bool {
        let guest = !site.runtime || site.invocation is Member || site.invocation is Builtin;
        let detached = site.constructor || site.invocation is Boxed || site.invocation is Builtin;
        let exposed = base is Open || (detached && local.is_none() &&
            (base matches Provenance::Known(m) && !(m is Empty)));
        if guest && exposed && (field is Member || field is Prototype) {
            let key = match field { Selector::Member(_, name) => name, _ => Property::Any };
            self.published(after, Change::Indirect, key, a, b, before, jobs)
        } else { self == after && a == b && before == jobs }
    }

    pub(super) closed spec fn row(self, name: Option<NameId>) -> Seq<Edit> {
        let i = Fact::Property(name).address().1 as int;
        if i < self.0@.len() { self.0@[i]@ } else { seq![] }
    }

    pub(super) open spec fn indexed(self) -> bool {
        forall |n: Option<NameId>, i: int| 0 <= i < self.row(n).len() ==> (#[trigger] self.row(n)[i]).1.channel() == n
    }

    spec fn revised(self, after: Self, name: Option<NameId>, event: Edit) -> bool {
        forall |n: Option<NameId>| #[trigger] after.row(n) == if n == name {
            crate::coverage::add(self.row(n), event)
        } else { self.row(n) }
    }

    proof fn preserve(self, after: Self, e: Edit)
        requires self.indexed(), self.revised(after, e.1.channel(), e)
        ensures after.indexed()
    {
        assert forall |n: Option<NameId>, i: int| 0 <= i < after.row(n).len() implies
            (#[trigger] after.row(n)[i]).1.channel() == n by {
            if i < self.row(n).len() { assert(after.row(n)[i] == self.row(n)[i]); }
        }
    }

    pub(super) closed spec fn published<V, H, B: Notify>(self, after: Self, kind: Change, key: Property,
        a: Subscriptions<V, H>, b: Subscriptions<V, H>, before: B, jobs: B) -> bool {
        let name = key.channel();
        let event = (kind, unknown(key));
        &&& if self.row(name).contains(event) { a == b && before == jobs }
            else { announced(a, b, before, jobs, Fact::Property(name), None) }
        &&& self.revised(after, name, event)
    }

    pub(super) closed spec fn observed<T: RecordModel, V, H>(self, t: &T, kind: Change, key: Property,
        a: Subscriptions<V, H>, b: Subscriptions<V, H>, owner: InstanceId, out: bool) -> bool {
        &&& b.ready() && a.cache == b.cache && a.active_site == b.active_site
        &&& forall |g: Fact| #[trigger] a.dependency(g).readers.to_set().subset_of(b.dependency(g).readers.to_set())
        &&& self.valid(t, kind, key, b, current(a.active_site, owner), out)
    }

    spec fn valid<T: RecordModel, V, H>(self, t: &T, kind: Change, key: Property,
        subs: Subscriptions<V, H>, reader: Reader, out: bool) -> bool {
        &&& out == (key.channel().is_none() || exists |n: Option<NameId>| #[trigger] touched(t, self.row(n), kind, key))
        &&& !out ==> forall |field: Property| #[trigger] intersects(t, key, field) ==>
            subs.dependency(Fact::Property(field.channel())).readers.contains(reader)
    }

    // One induction step from a read to the next notification. Hits are monotone.
    proof fn stable<T: RecordModel, V, H, B: Notify>(self, after: Self, t: &T, kind: Change,
        key: Property, reader: Reader, out: bool, write: Change, field: Property,
        a: Subscriptions<V, H>, b: Subscriptions<V, H>, before: B, jobs: B)
        requires self.valid(t, kind, key, a, reader, out),
            self.published(after, write, field, a, b, before, jobs),
        ensures after.valid(t, kind, key, b, reader, out)
            || jobs.sequence().skip(before.sequence().len() as int).contains(reader),
    {
        let n = field.channel();
        assert forall |m: Option<NameId>, i: int| 0 <= i < self.row(m).len() implies
            after.row(m)[i] == #[trigger] self.row(m)[i] by {}
        if out && key.channel().is_some() {
            let m = choose |m: Option<NameId>| #[trigger] touched(t, self.row(m), kind, key);
            assert(touched(t, after.row(m), kind, key));
        } else if !out {
            let readers = a.dependency(Fact::Property(n)).readers;
            if readers.contains(reader) && !self.row(n).contains((write, unknown(field))) {
                assert(jobs.sequence().skip(before.sequence().len() as int) =~= readers);
                return;
            }
            assert(intersects(t, key, field) ==> readers.contains(reader));
            assert forall |m: Option<NameId>| !(#[trigger] touched(t, after.row(m), kind, key)) by {
                assert(!touched(t, self.row(m), kind, key));
            }
        }
    }
}

pub(super) open spec fn valid_args<T: RecordModel>(t: &T, a: Seq<Value>) -> bool {
    crate::fields::canonical(t) && a.all(|v: Value| t.valid(v.ty))
}

pub(super) open spec fn unknown(key: Property) -> Property {
    if key is Argument { Property::Any } else { key }
}

pub(super) open spec fn resolves<T: RecordModel, H: Copy>(
    t: &T, z: &T, call: Actuals<H>, k: Property, out: Property) -> bool {
    let fixed = crate::protocol::positions(call.args, call.spread).0;
    crate::records::keeps_types(t, z) && match k {
        Property::Argument(i) if i < fixed.len() => match (t.tag(fixed[i as int].ty), fixed[i as int].origin) {
            (Form::Literal(n), _) => out matches Property::Field(f) && z.spelling(f) == t.text(n),
            (_, Provenance::Parameter(j)) => out == Property::Argument(j),
            _ => out == Property::Any,
        },
        _ => out == unknown(k),
    }
}

pub(super) open spec fn rebased<T: RecordModel, H: Copy>(
    t: &T, z: &T, call: Actuals<H>, k: Selector, out: Selector) -> bool {
    crate::records::keeps_types(t, z) && match (k, out) {
        (Selector::Member(x, p), Selector::Member(y, q)) | (Selector::Own(x, p), Selector::Own(y, q)) |
        (Selector::Enumerated(x, p), Selector::Enumerated(y, q)) => x == y && resolves(t, z, call, p, q),
        (Selector::Absent(p), Selector::Absent(q))
        | (Selector::Reconfigured(p), Selector::Reconfigured(q)) => resolves(t, z, call, p, q),
        _ => k == out,
    }
}

broadcast use { Seq::<_>::lemma_take_any_succ, crate::coverage::prefixes, vstd::seq_lib::lemma_seq_contains_after_push };
type Candidate = (Selector, LocId);

pub(super) closed spec fn direct<T: RecordModel>(
    t: &T, p: Property, x: Seq<Candidate>, out: Option<LocId>, done: bool) -> bool {
    let clear = x.all(|s: Candidate| match s.0 {
        Selector::Member(_, k) => s.0 == Selector::Member(Data, p) || !intersects(t, p, k),
        Selector::Absent(k) | Selector::Reconfigured(k) => !intersects(t, p, k),
        _ => !matches!(s.0, Selector::Prototype | Selector::Integrity | Selector::Reentry),
    });
    &&& !done ==> clear
    &&& match out {
        Some(id) => clear && x.contains((Selector::Member(Data, p), id)),
        None => !clear || forall |i: LocId| !(#[trigger] x.contains((Selector::Member(Data, p), i))),
    }
}
}
