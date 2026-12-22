use crate::records::RecordModel;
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
        (Enumerated(..), Member(..)) => true,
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

pub(super) open spec fn publishes_iterator<T: RecordModel>(t: &T, key: Selector, base: Provenance,
    local: Option<OriginId>, site: Writer, iterator: Property, out: Option<DynamicSource>) -> bool {
    let guest = !site.runtime || site.invocation is Member || site.invocation is Builtin;
    let unbound = site.constructor || site.invocation is Boxed || site.invocation is Builtin;
    let live = base is Open || (unbound && local.is_none() &&
        (base matches Provenance::Known(m) && !(m is Empty)));
    let method = key is Prototype || matches_slot(t, Selector::Has(iterator), key);
    out == if guest && live && method { Some(DynamicSource::UnboundIteratorWrite) } else { None }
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

broadcast use { crate::coverage::prefixes, vstd::seq_lib::lemma_seq_contains_after_push };
type Candidate = (Selector, LocId);

pub(super) closed spec fn direct<T: RecordModel>(
    t: &T, p: Property, x: Seq<Candidate>, out: Option<LocId>, done: bool) -> bool {
    let clear = x.all(|s: Candidate| match s.0 {
        Selector::Member(_, k) => s.0 == Selector::Member(Data, p) || !intersects(t, p, k),
        Selector::Absent(k) | Selector::Reconfigured(k) => !intersects(t, p, k),
        _ => !matches!(s.0, Selector::Prototype|Selector::Integrity),
    });
    &&& !done ==> clear
    &&& match out {
        Some(id) => clear && x.contains((Selector::Member(Data, p), id)),
        None => !clear || forall |i: LocId| !(#[trigger] x.contains((Selector::Member(Data, p), i))),
    }
}
}
