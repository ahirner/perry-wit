use vstd::{laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq}, std_specs::btree::*};
verus! {
broadcast use {
    vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq,
    vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq,
};

pub(super) closed spec fn usable<K: Ord, V>(m: &BTreeMap<K, V>) -> bool {
    obeys_cmp::<K>() && obeys_cmp_concrete_eq::<K>() && btree_map_inv(m)
}

pub(super) closed spec fn at_site<K, V>(m: Map<(Option<ExprIdx>, K), V>, p: Option<ExprIdx>, k: K) -> Option<V> {
    if m.contains_key((p, k)) { Some(m[(p, k)]) }
    else if m.contains_key((None, k)) { Some(m[(None, k)]) } else { None }
}

#[verifier::ext_equal]
pub(super) enum Event {
    Link(InstanceId, Runtime, InstanceId),
    Probe(InstanceId, Provenance, Probe, Option<CallProbe>),
    Reentry(InstanceId, Provenance),
    Import(InstanceId, Option<ExprIdx>, Runtime, InstanceId, Seq<Value>, Provenance),
    Other,
}

pub(super) struct Log {
    pub(super) active: Option<(InstanceId, Option<Point>)>,
    pub(super) events: Seq<Event>,
}

impl Log {
    pub(super) closed spec fn point(self, c: InstanceId) -> Option<ExprIdx> {
        match self.active { Some((owner, Some(Point::Expression(i)))) if owner == c => Some(i), _ => None }
    }

    pub(super) closed spec fn record(self, e: Event) -> Self { Log { events: self.events.push(e), ..self } }
}

pub(super) trait PlanModel: Sized {
    spec fn routes(&self) -> Sites<InstanceId, IteratorTargets>;
    spec fn log(&self) -> Log;
}

pub(super) closed spec fn emitted<P: PlanModel>(a: &P, b: &P, e: Event) -> bool {
    b.log().events == a.log().events.push(e)
}

pub(super) closed spec fn linked<P: PlanModel, E>(
    a: &P, b: &P, c: InstanceId, f: Runtime, out: Result<InstanceId, E>) -> bool {
    if let Ok(t) = out { b.routes() == a.routes() && b.log() == a.log().record(Event::Link(c, f, t)) } else { true }
}

pub(super) closed spec fn planned<P: PlanModel, E>(a: &P, b: &P, c: InstanceId, out: Result<(), E>) -> bool {
    if out.is_ok() {
        let x = a.routes();
        let z = b.routes();
        let site = a.log().point(c);
        let t = at_site(z@, site, c).unwrap();
        &&& usable(&z) && b.log().active == a.log().active
        &&& at_site(z@, site, c).is_some() && z@ == x@.insert((site, c), t)
        &&& b.log().events =~= a.log().events + seq![
            Event::Link(c, Runtime::OpenIterator, t.open),
            Event::Link(c, Runtime::StepIterator, t.step),
            Event::Link(c, Runtime::IteratorValue, t.value),
            Event::Link(c, Runtime::CloseIterator, t.close),
        ]
    } else { true }
}

#[verifier::spinoff_prover]
proof fn registry_keys()
    ensures obeys_cmp::<(Option<ExprIdx>, InstanceId)>(), obeys_cmp_concrete_eq::<(Option<ExprIdx>, InstanceId)>(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
}

pub(super) closed spec fn imported<H: Copy>(a: Actuals<H>, role: Role, target: InstanceId, out: Provenance) -> Event {
    match a.site.operation {
        Operation::Generated(p, f) if role == Role::Call(0) && a.site.context.is_none()
            && a.receiver == Provenance::EMPTY && a.function == Provenance::EMPTY
            && a.reject.is_none() && a.spread.is_none()
            => Event::Import(a.site.owner, p, f, target, a.args@, out),
        _ => Event::Other,
    }
}

spec fn state(p: Provenance) -> Value {
    Value { ty: Ty::DYNAMIC, origin: p }
}

spec fn scalar(ty: Ty) -> Value {
    Value { ty, origin: Provenance::EMPTY }
}

spec fn result(e: Event) -> Provenance {
    match e { Event::Import(_, _, _, _, _, r) => r, _ => arbitrary() }
}

pub(super) closed spec fn planned_iteration<P: PlanModel>(
    a: &P, b: &P, c: InstanceId, src: Provenance, out: Provenance) -> bool {
    use Event::Import;
    let p = a.log().point(c);
    let s = a.log().events;
    let e = b.log().events;
    let n = s.len() as int;
    if let Some(t) = at_site(a.routes()@, p, c) {
        let q = Event::Probe(c, src, Probe::Iterator, Some(CallProbe::Known));
        let opened = result(e[n + 1]);
        let receiver = state(opened);
        ||| (e == s.push(Event::Probe(c, src, Probe::Iterator, None)) && out == Provenance::EMPTY)
        ||| (e == s.push(Event::Probe(c, src, Probe::Iterator, Some(CallProbe::Opaque))).push(Event::Reentry(c, src))
            && out == Provenance::UNKNOWN)
        ||| e =~~= s.push(q)
            .push(Import(c, p, Runtime::OpenIterator, t.open, seq![state(src), scalar(Ty::BOOLEAN)], opened))
            .push(Import(c, p, Runtime::StepIterator, t.step, seq![receiver, scalar(Ty::NUMBER)], result(e[n + 2])))
            .push(Import(c, p, Runtime::IteratorValue, t.value, seq![receiver], out))
            .push(Import(c, p, Runtime::CloseIterator, t.close, seq![receiver, scalar(Ty::BOOLEAN)], result(e[n + 4])))
    } else { e == s && out == Provenance::EMPTY }
}
}
