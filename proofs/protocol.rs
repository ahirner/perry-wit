use crate::{Selector, sites::{Edge, Effect, PropertyCall}};
use vstd::std_specs::btree::btree_map_inv;
verus! {
broadcast use {
    vstd::laws_cmp::group_laws_cmp,
    vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq,
    vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq,
};

pub(super) open spec fn positions<T>(args: &[T], spread: Option<usize>) -> (Seq<T>, Option<usize>) {
    if let Some(i) = spread { (args@.take(vstd::math::min(i as int, args.len() as int)), None) }
    else { (args@, Some(args.len())) }
}

impl PropertyCall {
    pub(super) open spec fn column(self, i: int) -> Option<Selector> {
        if i == 0 && (self is MapSet || self is SetAdd) { Some(Selector::CollectionKey) }
        else if i == 1 && self is MapSet { Some(Selector::CollectionValue) } else { None }
    }

    pub(super) open spec fn context<T: crate::records::RecordModel>(self, types: &T, receiver: Ty,
        prior: Seq<Ty>, spread: Option<usize>) -> Option<Ty> {
        let i = prior.len() as int;
        match types.tag(receiver) {
            crate::Form::Generic { args, .. } if spread.is_none() && self.column(i).is_some()
                && i < types.lists()[args].len() => Some(types.lists()[args][i]),
            _ => None,
        }
    }
}

impl<'a, H: Copy> Actuals<'a, H> {
    pub(super) open spec fn unbound(site: Site<H>, args: &'a [Value]) -> Self {
        Self { site, args, receiver: Provenance::EMPTY, function: Provenance::EMPTY, reject: None, spread: None }
    }

    pub(super) open spec fn resolved(self, role: Role, call: Option<PropertyCall>, out: (Edge<H>, Effect<'a>)) -> bool {
        let fixed = positions(self.args, self.spread).0;
        let key = if fixed.len() > 1 { fixed[1].ty } else { Ty::DYNAMIC };
        &&& out.0 == (Edge { caller: self.site.owner, operation: self.site.operation, role })
        &&& match call {
            None | Some(PropertyCall::MapGet | PropertyCall::MapSet | PropertyCall::SetAdd) => out.1 matches Effect::Sources(s) && s.len() == 0,
            Some(PropertyCall::Get) => out.1 == Effect::Read(key),
            Some(PropertyCall::Set) => out.1 == Effect::Write(key),
            Some(PropertyCall::Assign) => if self.spread.is_some() { out.1 == Effect::Write(Ty::DYNAMIC) }
                else { out.1 matches Effect::Sources(s) && s@ =~= self.args@.skip(if self.args.len() == 0 { 0 } else { 1 }) },
        }
    }
}

pub(super) closed spec fn ordinal(p: Option<ExprIdx>) -> Option<u32> {
    match p { Some(x) => Some(x.0), None => None }
}

pub(super) closed spec fn at_site<V>(m: Map<(Option<u32>, u32), V>, p: Option<ExprIdx>, k: u32) -> Option<V> {
    let i = ordinal(p);
    if m.contains_key((i, k)) { Some(m[(i, k)]) }
    else if m.contains_key((None, k)) { Some(m[(None, k)]) } else { None }
}

#[verifier::ext_equal]
pub(super) enum Event {
    Link(InstanceId, Runtime, InstanceId),
    Probe(InstanceId, Provenance, Probe, Option<CallProbe>),
    Source(InstanceId, DynamicSource, bool),
    Reentry(InstanceId, Provenance),
    Import(CallSite, Runtime, InstanceId, Seq<Value>, Provenance),
    Other,
}

pub(super) trait PlanModel: Sized {
    spec fn routes(&self) -> Sites<IteratorTargets>;
    spec fn active_site(&self) -> Option<(InstanceId, Option<Point>)>;
    spec fn events(&self) -> Seq<Event>;
}

pub(super) closed spec fn ready<P: PlanModel>(p: &P) -> bool { btree_map_inv(&p.routes()) }

pub(super) closed spec fn point<P: PlanModel>(p: &P, c: InstanceId) -> Option<ExprIdx> {
    match p.active_site() { Some((owner, Some(Point::Expression(i)))) if owner == c => Some(i), _ => None }
}

pub(super) closed spec fn emitted<P: PlanModel>(a: &P, b: &P, e: Event) -> bool {
    &&& b.events() == a.events().push(e)
    &&& e is Link ==> a.routes() == b.routes() && a.active_site() == b.active_site()
}

pub(super) closed spec fn planned<P: PlanModel, E>(a: &P, b: &P, c: InstanceId, out: Result<(), E>) -> bool {
    if out.is_ok() {
        let x = a.routes();
        let z = b.routes();
        let site = point(a, c);
        let t = at_site(z@, site, c.0).unwrap();
        &&& btree_map_inv(&z) && b.active_site() == a.active_site()
        &&& at_site(z@, site, c.0).is_some() && z@ == x@.insert((ordinal(site), c.0), t)
        &&& b.events() =~= a.events() + seq![
            Event::Link(c, Runtime::OpenIterator, t.open),
            Event::Link(c, Runtime::StepIterator, t.step),
            Event::Link(c, Runtime::IteratorValue, t.value),
            Event::Link(c, Runtime::CloseIterator, t.close),
        ]
    } else { true }
}

pub(super) closed spec fn imported<H: Copy>(a: Actuals<H>, role: Role, target: InstanceId, out: Provenance) -> Event {
    match a.site.operation {
        Operation::Generated(p, f) if role == Role::Call(0) && a.site.context.is_none()
            && a == Actuals::unbound(a.site, a.args) => Event::Import((a.site.owner, p), f, target, a.args@, out),
        _ => Event::Other,
    }
}

pub(super) open spec fn resolved(s: Seq<Event>, e: Seq<Event>, c: InstanceId,
    src: Provenance, p: Probe, out: Option<CallProbe>) -> bool {
    let opaque = Some(CallProbe::Opaque);
    ||| (p != Probe::Iterator || out != opaque) && e == s.push(Event::Probe(c, src, p, out))
    ||| p == Probe::Iterator && (out == opaque || out.is_none()) &&
        e == s.push(Event::Probe(c, src, p, opaque)).push(Event::Source(c, DynamicSource::UnboundIteratorWrite, out.is_some()))
}

pub(super) closed spec fn planned_iteration<P: PlanModel>(
    a: &P, b: &P, c: InstanceId, src: Provenance, out: Provenance) -> bool {
    use Event::Import;
    use Runtime::*;
    let p = point(a, c);
    let s = a.events();
    let e = b.events();
    let n = s.len() as int;
    if let Some(t) = at_site(a.routes()@, p, c.0) {
        let q = Event::Probe(c, src, Probe::Iterator, Some(CallProbe::Known));
        let opened = e[n + 1]->Import_4;
        let dynamic = |origin: Provenance| Value { ty: Ty::DYNAMIC, origin };
        let scalar = |ty: Ty| Value { ty, origin: Provenance::EMPTY };
        let receiver = dynamic(opened);
        ||| (resolved(s, e, c, src, Probe::Iterator, None) && out == Provenance::EMPTY)
        ||| (e == s.push(Event::Probe(c, src, Probe::Iterator, Some(CallProbe::Opaque)))
            .push(Event::Source(c, DynamicSource::UnboundIteratorWrite, true))
            .push(Event::Reentry(c, src)) && out == Provenance::UNKNOWN)
        ||| e =~~= s.push(q)
            .push(Import((c, p), OpenIterator, t.open, seq![dynamic(src), scalar(Ty::BOOLEAN)], opened))
            .push(Import((c, p), StepIterator, t.step, seq![receiver, scalar(Ty::NUMBER)], e[n + 2]->Import_4))
            .push(Import((c, p), IteratorValue, t.value, seq![receiver], out))
            .push(Import((c, p), CloseIterator, t.close, seq![receiver, scalar(Ty::BOOLEAN)], e[n + 4]->Import_4))
    } else { e == s && out == Provenance::EMPTY }
}
}
