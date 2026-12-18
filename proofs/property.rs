
verus! {
pub(super) trait NameModel: Sized {
    spec fn spelling(&self, name: NameId) -> Seq<u8>;
    spec fn numeric_name(&self, name: NameId) -> bool;
}

pub(super) open spec fn includes<T: NameModel>(t: &T, key: Property, part: Property) -> bool {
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

pub(super) open spec fn intersects<T: NameModel>(t: &T, a: Property, b: Property) -> bool {
    a == b || includes(t, a, b) || includes(t, b, a)
}

pub(super) open spec fn changes<T: NameModel>(t: &T, w: Write, base: OriginId, field: Property) -> bool {
    match w {
        Write::Property(target, key) => (target.is_none() || target == Some(base)) && intersects(t, key, field),
        _ => false,
    }
}

pub(super) open spec fn deleted(a: Selector, b: Selector, common: spec_fn(Property, Property) -> bool) -> bool {
    matches!((a, b), (Selector::Absent(k), Selector::Member(Data, Property::Field(n))) if common(k, Property::Field(n)))
}

pub(super) open spec fn touches(a: Selector, b: Selector, common: spec_fn(Property, Property) -> bool) -> bool {
    (a == b && !matches!(a, Selector::Has(_)|Selector::Holes)) || deleted(a, b, common) || deleted(b, a, common) ||
        match b {
            Selector::Member(p, k) => match a {
                Selector::Member(q, l)|Selector::Own(q, l) => p == q && common(k, l),
                Selector::Enumerated(..) => true,
                Selector::Has(l) => common(k, l),
                _ => false,
            },
            Selector::Absent(k) => a is Holes && common(k, Property::Element),
            _ => false,
        }
}

pub(super) open spec fn matches_slot<T: NameModel>(t: &T, a: Selector, b: Selector) -> bool {
    touches(a, b, |x: Property, y: Property| intersects(t, x, y))
}

pub(super) trait LiteralModel: crate::records::RecordModel {
    spec fn text(&self, name: Self::Name) -> Seq<u8>;
}

pub(super) open spec fn valid_args<T: Literals>(t: &T, a: Seq<Value>) -> bool {
    crate::lattice::canonical(t) && forall |i: int| 0 <= i < a.len() ==> t.valid(#[trigger] a[i].ty)
}

pub(super) open spec fn unknown(key: Property) -> Property {
    if key is Argument { Property::Any } else { key }
}

pub(super) open spec fn resolves<T: Literals>(
    t: &T, z: &T, a: Seq<Value>, spread: Option<usize>, k: Property, out: Property) -> bool {
    if let Property::Argument(i) = k {
        if i >= a.len() || (spread.is_some() && spread.unwrap() <= i) {
            out == Property::Any
        } else {
            let value = a[i as int];
            if let Form::Literal(n) = t.tag(value.ty) {
                match out { Property::Field(f) => z.spelling(f) == t.text(n), _ => false }
            } else if let Provenance::Parameter(j) = value.origin { out == Property::Argument(j) }
            else { out == Property::Any }
        }
    } else { out == k }
}

pub(super) open spec fn rebased<T: Literals>(
    t: &T, z: &T, a: Seq<Value>, spread: Option<usize>, k: Selector, out: Selector) -> bool {
    match (k, out) {
        (Selector::Member(x, p), Selector::Member(y, q)) | (Selector::Own(x, p), Selector::Own(y, q)) |
        (Selector::Enumerated(x, p), Selector::Enumerated(y, q)) => x == y && resolves(t, z, a, spread, p, q),
        (Selector::Absent(p), Selector::Absent(q)) => resolves(t, z, a, spread, p, q),
        _ => k == out,
    }
}

broadcast use Seq::<_>::lemma_push_to_set_commute;
type Candidate = (Selector, LocId);

pub(super) trait CandidateList: Sized {
    spec fn remaining(&self) -> Seq<Candidate>;
}

pub(super) open spec fn step<C: CandidateList>(a: &C, b: &C, v: Option<Candidate>) -> bool {
    let x = a.remaining();
    if let Some(item) = v {
        x == b.remaining().push(item)
    } else { x.len() == 0 && b.remaining() == x }
}

spec fn obstructs<T: NameModel>(t: &T, p: Property, s: Selector) -> bool {
    match s {
        Selector::Member(_, k) => s != Selector::Member(Data, p) && intersects(t, p, k),
        Selector::Absent(k) => intersects(t, p, k),
        _ => matches!(s, Selector::Prototype|Selector::Integrity),
    }
}

spec fn blocked<T: NameModel>(t: &T, p: Property, x: Set<Candidate>) -> bool {
    exists |s: Candidate| #[trigger] x.contains(s) && obstructs(t, p, s.0)
}

spec fn data(x: Set<Candidate>, p: Property, id: LocId) -> bool {
    x.contains((Selector::Member(Data, p), id))
}

pub(super) closed spec fn direct<T: NameModel, C: CandidateList>(
    t: &T, p: Property, a: &C, out: Option<LocId>) -> bool {
    let x = a.remaining().to_set();
    &&& out.is_some() <==> !blocked(t, p, x)
        && exists |i: LocId| #[trigger] x.contains((Selector::Member(Data, p), i))
    &&& out.is_some() ==> data(x, p, out.unwrap())
}

pub(super) closed spec fn examined<T: NameModel, C: CandidateList>(
    t: &T, p: Property, a: &C, b: &C, slot: Option<LocId>) -> bool {
    let x = a.remaining().to_set();
    let y = b.remaining().to_set();
    &&& y.subset_of(x)
    &&& blocked(t, p, x) ==> blocked(t, p, y)
    &&& slot.is_some() ==> data(x, p, slot.unwrap())
    &&& slot.is_none() ==> forall |i: LocId| #[trigger] x.contains((Selector::Member(Data, p), i)) ==> data(y, p, i)
}
}
