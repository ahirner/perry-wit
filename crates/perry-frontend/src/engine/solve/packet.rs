use super::{
    HashMap, InstanceId, Reader, Slot, TypeTable, Value,
    agenda::Agenda,
    fact::Fact,
    index::Node,
    member::{Access, Object, Port},
    property::{Property, Provenance, Selector},
    transfer::Transfer,
};
use crate::engine::relation::OriginId;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum PortId {
    Register(u32),
    Field(usize, Selector, Option<OriginId>),
}

#[derive(Clone, Copy)]
pub(super) enum Payload {
    Atom(Value),
    Reference(super::Ty, u32),
}

#[derive(Default)]
pub(super) struct Interface(pub(super) Vec<(PortId, Payload)>);

pub(super) type Word = (
    (usize, Option<(u32, u32)>),
    (u32, (u32, u32)),
    (u32, u32),
    Option<Atom>,
);

impl PortId {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.word(value)))]
    pub(super) fn word(self, value: Payload) -> Word {
        let (position, destination, property) = match self {
            Self::Register(r) => (r as usize, None, (0, (0, 0))),
            Self::Field(i, p, route) => (
                i,
                match route {
                    Some(o) => Some(o.0),
                    None => None,
                },
                match p {
                    Selector::Member(part, k) => (8 + part as u32, k.name()),
                    Selector::Prototype => (1, (0, 0)),
                    Selector::Absent(k) => (2, k.name()),
                    Selector::Has(k) => (3, k.name()),
                    Selector::Holes => (4, (0, 0)),
                    Selector::Fulfilled => (5, (0, 0)),
                    Selector::Rejected => (6, (0, 0)),
                    Selector::Capture(id) => (7, (id.0, 0)),
                },
            ),
        };
        match value {
            Payload::Reference(ty, i) => ((position, destination), property, (i, ty.0), None),
            Payload::Atom(d) => ((position, destination), property, (0, 0), Some(d.atom())),
        }
    }
}

impl Interface {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self.stamp()))]
    pub(super) fn signature(&self, spare: &mut Vec<Word>) -> Vec<Word> {
        let mut words = Vec::new();
        if spare.len() < self.0.len() {
            words = Vec::with_capacity(self.0.len());
        } else {
            std::mem::swap(&mut words, spare);
            words.clear();
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant words@.len()==i,
            forall |k:int|0<=k<i ==> #[trigger] words@[k]==self.stamp()[k]))]
        for i in 0..self.0.len() {
            let (port, payload) = self.0[i];
            words.push(port.word(payload));
        }
        proof_decl! {assert(words@ =~= self.stamp());}
        words
    }
}

pub(super) struct Names {
    pub(super) objects: Vec<OriginId>,
    pub(super) ids: HashMap<(u32, u32), usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Names {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.valid(),out.objects@ =~= seq![]))]
    pub(super) fn new() -> Self {
        Self {
            objects: Vec::new(),
            ids: HashMap::default(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(k=>requires old(self).valid(),!o.shared(),
        ensures final(self).valid(),
            k<final(self).objects@.len(),final(self).objects@[k as int]==o,
            final(self).objects@==if old(self).objects@.contains(o){old(self).objects@}else{old(self).objects@.push(o)}))]
    pub(super) fn bind(&mut self, o: OriginId) -> usize {
        proof_decl! {broadcast use Seq::<_>::lemma_index_contains;}
        if let Some(&v) = self.ids.get(&o.0) {
            return v;
        }
        let n = self.objects.len();
        self.ids.insert(o.0, n);
        self.objects.push(o);
        n
    }
}

impl Property {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.name()))]
    pub(super) fn name(self) -> (u32, u32) {
        match self {
            Self::Field(id) => (0, id.0),
            Self::Symbol(id) => (2, id.0),
            Self::AnySymbol => (3, 0),
            Self::Item(i) => (4, i),
            Self::Element => (5, 0),
            Self::Index => (6, 0),
            Self::Any => (7, 0),
        }
    }
}

pub(super) type Atom = (u32, u32, (u32, u32));
impl Value {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.atom()))]
    pub(super) fn atom(self) -> Atom {
        let (tag, data) = match self.origin {
            Provenance::Scalar => (0, (0, 0)),
            Provenance::Missing => (1, (0, 0)),
            Provenance::Open => (2, (0, 0)),
            Provenance::Object(o) => (3, o.0),
            Provenance::Key(k) => (4, k.name()),
            Provenance::Inherited(id, name) => (5, (id, name.0)),
        };
        (tag, self.ty.0, data)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.object()))]
    pub(super) fn object(self) -> Option<OriginId> {
        match self.origin {
            Provenance::Object(o) => Some(o),
            _ => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.on(o)))]
    pub(super) fn on(self, o: OriginId) -> Self {
        Self {
            origin: Provenance::Object(o),
            ..self
        }
    }
}

impl Interface {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(names).valid(),old(rows).valid(t),
        forall |i:int|0<=i<roots@.len() && formals>0 ==> (#[trigger] roots@[i]).0<3,
        ensures old(names).objects@.len()+final(self).0@.len()>=final(names).objects@.len()-(out is None) as int,
            if out is None {final(names).objects@.len()>u32::MAX} else {
            &&& final(self).observed(old(names).objects@,*old(rows),*final(names),*final(rows),reader,formals,roots@,t)
            &&& final(names).valid() && final(self).fits(*final(names),formals>0)
            &&& old(rows).steady(*final(rows),t)
            &&& old(names).objects@.is_prefix_of(final(names).objects@)
        }))]
    pub(super) fn observe(
        &mut self,
        rows: &mut Transfer,
        roots: &[(u32, Slot)],
        names: &mut Names,
        formals: usize,
        reader: Reader,
        t: &TypeTable,
    ) -> Option<()> {
        self.0.clear();
        proof_decl! {
            let ghost q=Read{log:rows.history(),reader,cut:formals};
            let ghost u=self.point(*names,*rows);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.trace(old(names).objects@,*old(rows),*names,*rows,formals,q.direct(u,roots@.take(j as int)),t)))]
        for j in 0..roots.len() {
            let (reg, at) = roots[j];
            self.row(rows, at, PortId::Register(reg), names, reader, t)?;
        }
        let mut i = 0;
        proof_decl! {let ghost start=q.direct(u,roots@);}
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i<=names.objects@.len(),
            self.trace(old(names).objects@,*old(rows),*names,*rows,formals,q.heap(start,names.objects@.take(i as int)),t),
            decreases usize::MAX-i))]
        while i < names.objects.len() {
            let o = names.objects[i];
            rows.subscribe(Node::Object(Object::Local(o)), reader, t);
            let mut cursor = 0;
            proof_decl! {
                let ghost first=self.point(*names,*rows);
                let ghost xs=history(q.log,Node::Object(Object::Local(o)));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant
                i<names.objects@.len(),names.objects@[i as int]==o,first.names.take(i as int)==names.objects@.take(i as int),cursor<=xs.len(),
                self.trace(old(names).objects@,*old(rows),*names,*rows,formals,q.writes(first,i,xs.take(cursor as int)),t),
                decreases usize::MAX-cursor))]
            while let Some(Fact::Site(access)) =
                rows.index
                    .next(Node::Object(Object::Local(o)), &mut cursor, t)
            {
                let Port::Write(slot) = access.port else {
                    unreachable!()
                };
                if i < formals && slot.0.0 == u32::MAX - 1 {
                    continue;
                }
                self.row(
                    rows,
                    slot,
                    PortId::Field(i, access.property, access.writeback()),
                    names,
                    reader,
                    t,
                )?;
            }
            i += 1;
        }
        Some(())
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(rows).valid(t),old(names).valid(),
        ensures old(names).objects@.len()+final(self).0@.len()>=final(names).objects@.len()+old(self).0@.len()-(out is None) as int,
            if out is None {final(names).objects@.len()>u32::MAX} else {
            &&& old(rows).steady(*final(rows),t) && final(names).valid()
            &&& old(names).objects@.is_prefix_of(final(names).objects@)
            &&& final(self).point(*final(names),*final(rows))==
                (Read{log:old(rows).history(),reader,cut:0}).row(old(self).point(*old(names),*old(rows)),port,at)
            &&& forall |b:bool|old(self).fits(*old(names),b) && port.permitted(*old(names),b) ==> #[trigger] final(self).fits(*final(names),b)
        }))]
    fn row(
        &mut self,
        rows: &mut Transfer,
        at: Slot,
        port: PortId,
        names: &mut Names,
        reader: Reader,
        t: &TypeTable,
    ) -> Option<()> {
        rows.subscribe(Node::Slot(at), reader, t);
        let mut cursor = 0;
        proof_decl! {
            let ghost b=self.point(*names,*rows);
            let ghost vs=history(rows.history(),Node::Slot(at));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            old(rows).steady(*rows,t),names.valid(),
            old(names).objects@.is_prefix_of(names.objects@),cursor<=vs.len(),
            old(names).objects@.len()+self.0@.len()>=names.objects@.len()+old(self).0@.len(),
            self.point(*names,*rows)==b.load(port,vs.take(cursor as int)),
            forall |b:bool|old(self).fits(*old(names),b) && port.permitted(*old(names),b) ==> #[trigger] self.fits(*names,b),
            decreases usize::MAX-cursor))]
        while let Some(Fact::Publish(_, d)) = rows.index.next(Node::Slot(at), &mut cursor, t) {
            proof_decl! {let ghost was=*self;let ghost ids=*names;}
            let payload = match d.object() {
                Some(o) if !o.shared() => {
                    let k = names.bind(o);
                    let ordinal = u32::try_from(k).ok()?;
                    proof_decl! {assert(names.objects@[names.objects@.index_of(o)]==o);}
                    Payload::Reference(d.ty, ordinal)
                }
                _ => Payload::Atom(d),
            };
            self.0.push((port, payload));
            proof_decl! {
                assert forall |b:bool|was.fits(ids,b) && port.permitted(ids,b) implies #[trigger] self.fits(*names,b) by {}
            }
        }
        Some(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(store).valid(),objects.covers(names.objects@.len() as int),
        self.fits(*names,exits.is_some()),
        ensures out is None ==> final(store).atoms@.len()>u32::MAX,
            out matches Some(l) ==> final(store).valid() && old(store).atoms@<=final(store).atoms@ &&
            self.delivery(dst,exits,*names,objects.image(),*final(store),old(q)@)==(final(q)@,l@)))]
    pub(super) fn send(
        &self,
        dst: InstanceId,
        exits: Option<[Slot; 3]>,
        objects: Binding,
        names: &Names,
        store: &mut Store,
        q: &mut Agenda,
    ) -> Option<Vec<(OriginId, Slot)>> {
        let mut fields = Vec::new();
        let input = exits.is_none();
        proof_decl! {
            let ghost r=Run{actor:dst,exits,names:*names,actual:objects.image()};
            let ghost base=q@;
            let ghost rows=self.0@;
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            store.valid(),old(store).atoms@<=store.atoms@,
            r.issued(rows.take(j as int),base,store.atoms@,(q@,fields@))))]
        for j in 0..self.0.len() {
            proof_decl! {

                let ghost prev=(q@,fields@);
                let ghost m=store.atoms@;

            }
            let (p, x) = self.0[j];
            let (value, source) = match x {
                Payload::Reference(ty, i) => (
                    Value {
                        ty,
                        origin: Provenance::Object(objects.get(i as usize)),
                    },
                    Some(names.objects[i as usize]),
                ),
                Payload::Atom(v) => (v, None),
            };
            let at = match p {
                PortId::Register(r) => match exits {
                    Some(e) => e[r as usize],
                    None => dst.local(r),
                },
                PortId::Field(i, property, destination) => {
                    let n = u32::try_from(store.atoms.len()).ok()?;
                    let id = *store.atoms.entry(value.atom()).or_insert(n);
                    let slot = Slot((u32::MAX - if input { 1 } else { 2 }, id));
                    if let (false, Some(o)) = (input, source) {
                        fields.push((o, slot));
                    }
                    let (object, group) = match destination {
                        Some(o) => (o, objects.get(i).0.0),
                        None => (objects.get(i), 0),
                    };
                    q.push(Fact::Site(Access {
                        group,
                        object: Object::Local(object),
                        property,
                        port: Port::Write(slot),
                    }));
                    slot
                }
            };
            q.push(Fact::Publish(at, value));
            proof_decl! {
                assert(m<=store.atoms@);
                assert forall |a:Atoms| store.atoms@<=a implies
                    #[trigger] r.trace(rows.take(j+1),base,a)==(q@,fields@) by {
                    assert(r.trace(rows.take(j as int),base,a)==prev);
                    if p is Field {assert(store.atoms@.dom().contains(value.atom()));assert(a.dom().contains(value.atom()));}
                }
            }
        }
        Some(fields)
    }
}

pub(super) struct Store {
    pub(super) atoms: HashMap<Atom, u32>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Store {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.valid()))]
    pub(super) fn new() -> Self {
        Self {
            atoms: HashMap::default(),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Binding<'a> {
    Entry(&'a [OriginId]),
    Reply {
        actuals: &'a [OriginId],
        group: usize,
        site: u32,
    },
}

impl Binding<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.covers(i+1),returns (self.image())(i as int)))]
    fn get(self, i: usize) -> OriginId {
        match self {
            Self::Entry(xs) => xs[i],
            Self::Reply {
                actuals,
                group,
                site,
            } => {
                if i < actuals.len() {
                    actuals[i]
                } else if i == actuals.len() {
                    OriginId::module(group)
                } else {
                    use crate::engine::relation::{GLOBAL, RETURNED};
                    let region = if group == 0 { GLOBAL } else { RETURNED };
                    OriginId((region + site, (i - actuals.len() - 1) as u32))
                }
            }
        }
    }
}
