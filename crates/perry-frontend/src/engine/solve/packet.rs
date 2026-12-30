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
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum PortId {
    Register(u32),
    Field(usize, Selector, Option<OriginId>),
}

#[derive(Default)]
pub(super) struct Interface(pub(super) Vec<(PortId, Value)>);

pub(super) type Word = (
    (usize, Option<(u32, u32)>),
    (u32, (u32, u32)),
    (usize, u32),
    Option<Atom>,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PortId {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.word(value, index)))]
    pub(super) fn word(self, value: Value, index: Option<usize>) -> Word {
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
        match (value, index) {
            (v, Some(i)) => ((position, destination), property, (i, v.ty.0), None),
            (d, _) => ((position, destination), property, (0, 0), Some(d.atom())),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Interface {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.fits(false,*names),ensures out@==self.stamp(*names)))]
    pub(super) fn signature(&self, names: &Names, spare: &mut Vec<Word>) -> Vec<Word> {
        let mut words = Vec::new();
        if spare.len() < self.0.len() {
            words = Vec::with_capacity(self.0.len());
        } else {
            std::mem::swap(&mut words, spare);
            words.clear();
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant words@.len()==i,
            forall |j:int| 0<=j<i ==> #[trigger] words@[j]==self.stamp(*names)[j]))]
        for i in 0..self.0.len() {
            let (port, payload) = self.0[i];
            words.push(port.word(payload, names.position(payload)));
        }
        proof_decl! {assert(words@=~=self.stamp(*names));}
        words
    }
}

pub(super) struct Names {
    pub(super) objects: Vec<OriginId>,
    pub(super) ids: HashMap<(u32, u32), usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Names {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),self.knows(d),ensures out==self.ordinal(d)))]
    fn position(&self, d: Value) -> Option<usize> {
        match d.object() {
            Some(o) if !o.shared() => Some(*self.ids.get(&o.0).unwrap()),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.valid(),out.objects@.len()==0))]
    pub(super) fn new() -> Self {
        Self {
            objects: Vec::new(),
            ids: HashMap::default(),
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(i=>requires old(self).valid(),!singleton(o),ensures
        final(self).valid(),old(self).objects@.is_prefix_of(final(self).objects@),
        i<final(self).objects@.len(),final(self).objects@[i as int]==o,
        final(self).objects@==if old(self).objects@.contains(o) {old(self).objects@} else {old(self).objects@.push(o)}
    ))]
    pub(super) fn bind(&mut self, o: OriginId) -> usize {
        if let Some(&v) = self.ids.get(&o.0) {
            return v;
        }
        let n = self.objects.len();
        proof_decl! { assert(!self.objects@.contains(o)) by { if self.objects@.contains(o) {let i=self.objects@.index_of(o);assert(self.objects@[i]==o);} } }
        self.ids.insert(o.0, n);
        self.objects.push(o);
        n
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.on(o)))]
    pub(super) fn on(self, o: OriginId) -> Self {
        Self {
            origin: Provenance::Object(o),
            ..self
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Interface {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(rows).valid(t),old(names).valid(),
        ensures old(names).objects@.is_prefix_of(final(names).objects@),
            final(self).observed(*old(rows),*final(rows),*final(names),roots@,formals,reader),
            final(self).fits(false,*final(names)),
            final(self).rooted(old(names).objects@.len(),final(names).objects@)))]
    pub(super) fn observe(
        &mut self,
        rows: &mut Transfer,
        roots: &[(u32, Slot)],
        names: &mut Names,
        formals: usize,
        reader: Reader,
        t: &TypeTable,
    ) {
        self.0.clear();
        proof_decl! {
            let ghost h=old(rows).history();

        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            Query::args(h,roots@.take(j as int)).records(*old(rows),*rows,reader,*old(names),*names,*self,roots@)
        ))]
        for j in 0..roots.len() {
            let (reg, at) = roots[j];
            proof_decl! {
                broadcast use Seq::<_>::lemma_push_map_commute,Seq::<_>::lemma_flat_map_take_append;
            }
            rows.subscribe(Node::Slot(at), reader, t);
            self.row(&mut rows.index, at, PortId::Register(reg), names, t);
        }
        let mut i = 0;
        proof_decl! {let ghost start=Query::args(h,roots@);}
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            i<=names.objects@.len(),
            start.scan(h,names.objects@.take(i as int),formals).records(*old(rows),*rows,reader,*old(names),*names,*self,roots@),
            decreases usize::MAX-i))]
        while i < names.objects.len() {
            let o = names.objects[i];
            rows.subscribe(Node::Object(Object::Local(o)), reader, t);
            let mut cursor = 0;
            proof_decl! {
                let ghost xs=names.objects@.take(i as int);
                let ghost n=Node::Object(Object::Local(o));
                let ghost g=start.scan(h,xs,formals).watch(n);
                let ghost w=history(h,n);
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant
                i<names.objects@.len(),xs==names.objects@.take(i as int),names.objects@[i as int]==o,cursor<=w.len(),
                g.fields(h,i,formals,w.take(cursor as int)).records(*old(rows),*rows,reader,*old(names),*names,*self,roots@),
                decreases usize::MAX-cursor))]
            while let Some(Fact::Site(access)) =
                rows.index
                    .next(Node::Object(Object::Local(o)), &mut cursor, t)
            {
                let Port::Write(slot) = access.port else {
                    unreachable!()
                };
                proof_decl! {
                    assert(w.take(cursor as int).drop_last() =~= w.take(cursor-1));
                }
                if i < formals && slot.0.0 == u32::MAX - 1 {
                    continue;
                }
                rows.subscribe(Node::Slot(slot), reader, t);
                self.row(
                    &mut rows.index,
                    slot,
                    PortId::Field(i, access.property, access.writeback()),
                    names,
                    t,
                );
            }
            proof_decl! {
                assert(names.objects@.take(i+1).drop_last() =~= xs);
                assert(g.fields(h,i,formals,w).tracks(*old(rows),*rows,reader));
            }
            i += 1;
        }
        proof_decl! {
            assert(self.0@.is_prefix_of(self.0@));
            assert(names.objects@.is_prefix_of(names.objects@));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(index).valid(t),old(names).valid(),old(self).covers(*old(names)),
        port.parent(0) matches Some(j) ==> j<old(names).objects@.len(),
        ensures old(index).same(*final(index)),final(names).valid(),old(names).objects@.is_prefix_of(final(names).objects@),
        final(self).covers(*final(names)),
        forall |a:nat| introduced(old(self).0@,a,old(names).objects@) ==> #[trigger] introduced(final(self).0@,a,final(names).objects@),
        final(self).0@==old(self).0@+loads(port,history(old(index)@,Node::Slot(at)))
    ))]
    fn row(
        &mut self,
        index: &mut super::index::Index,
        at: Slot,
        port: PortId,
        names: &mut Names,
        t: &TypeTable,
    ) {
        let mut cursor = 0;
        proof_decl! {
            let ghost r=history(old(index)@,Node::Slot(at));
            let ghost s=old(self).0@;
            assert(s+loads(port,r.take(0)) =~= s);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            old(index).same(*index),names.valid(),old(names).objects@.is_prefix_of(names.objects@),
            forall |a:nat| introduced(old(self).0@,a,old(names).objects@) ==> #[trigger] introduced(self.0@,a,names.objects@),
            self.covers(*names),cursor<=r.len(),
            self.0@==s+loads(port,r.take(cursor as int)),
            decreases usize::MAX-cursor))]
        while let Some(Fact::Publish(_, d)) = index.next(Node::Slot(at), &mut cursor, t) {
            proof_decl! { let ghost prev=names.objects@; }
            if let Some(o) = d.object() {
                if !o.shared() {
                    names.bind(o);
                }
            }
            proof_decl! {
                let ghost k=cursor-1;
                assert(r[k]==Fact::Publish(at,d));
                let ghost b=self.0@;
                let ghost y=b.push((port,d));
                assert forall |a:nat| introduced(old(self).0@,a,old(names).objects@) implies #[trigger] introduced(y,a,names.objects@) by {
                    assert(introduced(b,a,prev));
                    assert forall |i:usize,z:Entries,x:Objects| a<=i<names.objects@.len() && y.is_prefix_of(z) && names.objects@.is_prefix_of(x)
                        implies #[trigger] crate::law::reachable(edges(z,x,a),i) by {
                        z.lemma_prefix_index_eq(y);
                        x.lemma_prefix_index_eq(names.objects@);
                        assert(b.is_prefix_of(z) && prev.is_prefix_of(x));
                        if i>=prev.len() {
                            assert(z[b.len() as int]==(port,d));
                            crate::law::follow(edges(z,x,a),port.parent(a),i);
                        }
                    }
                }
                assert((s+loads(port,r.take(k))).push((port,d)) =~= s+loads(port,r.take(k+1)));
            }
            self.0.push((port, d));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(store).valid(),objects.valid(),self.fits(exits.is_some(),*names),names.objects@.len()<=objects.image().len(),
        ensures old(store).extends(*final(store)),out is None ==> final(store).full(),
            out is Some ==> self.sent(dst,exits,*names,objects.image(),*final(store),old(q)@,final(q)@),
            out matches Some(v) ==> v@==if exits is Some {self.links(*names,objects.image(),*final(store))}else{seq![]}))]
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
        proof_decl! {let ghost t=Target{frame:dst,exits,x:objects.image()};let ghost b=self.0@;}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(store).extends(*store),
            forall |m:Atoms| #[trigger] store.atoms@.submap_of(m) ==> {
                &&& fields@==if input {seq![]}else{field_links(b.take(j as int),*names,objects.image(),m)}
                &&& t.produces(transport(b.take(j as int),*names,t.x),m,old(q)@,q@)
            }
        ))]
        for j in 0..self.0.len() {
            let (p, x) = self.0[j];
            proof_decl! { let ghost m=store.atoms@; }
            let value = match names.position(x) {
                Some(i) => x.on(objects.get(i)),
                None => x,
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
                    if let (false, Some(o)) = (input, x.object()) {
                        if !o.shared() {
                            fields.push((o, slot));
                        }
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
                assert(m.submap_of(store.atoms@));
                assert(indexed(store.atoms@));
                vstd::map_lib::lemma_submap_of_trans(old(store).atoms@,m,store.atoms@);
                assert(old(store).extends(*store));
                let ghost n=store.atoms@;
                if p is Field {assert(n.contains_key(value.atom()));}
                assert forall |u:Atoms| #[trigger] n.submap_of(u) implies {
                    &&& fields@==if input {seq![]}else{field_links(b.take(j+1),*names,objects.image(),u)}
                    &&& t.produces(transport(b.take(j+1),*names,t.x),u,old(q)@,q@)
                } by {
                    broadcast use Seq::<_>::lemma_push_map_commute,Seq::<_>::lemma_filter_push;
                    vstd::map_lib::lemma_submap_of_trans(m,n,u);
                    if p is Field {assert(u.dom().contains(value.atom()));assert(u[value.atom()]==n[value.atom()]);}
                    assert(b.take(j+1)==b.take(j as int).push(b[j as int]));assert(b.take(j+1)[j as int]==(p,x));
                    assert forall |z:Facts| #[trigger] q@.subset_of(z) <==>
                        old(q)@<=z && transport(b.take(j+1),*names,t.x).all(|e:(PortId,Value)|t.sends(e.0,e.1,u,z)) by {
                        crate::law::extend(transport(b.take(j as int),*names,t.x),(p,value),|e:(PortId,Value)|t.sends(e.0,e.1,u,z));
                    }
                }
            }
        }
        proof_decl! {assert(store.atoms@.submap_of(store.atoms@));}
        Some(fields)
    }
}

pub(super) struct Store {
    pub(super) atoms: HashMap<Atom, u32>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Store {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.valid()))]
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
        _count: usize,
    },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Binding<'_> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),i<self.image().len(),ensures out==self.image()[i as int]))]
    fn get(self, i: usize) -> OriginId {
        match self {
            Self::Entry(xs) => xs[i],
            Self::Reply {
                actuals,
                group,
                site,
                ..
            } => {
                if i < actuals.len() {
                    actuals[i]
                } else if i == actuals.len() {
                    OriginId::module(group)
                } else {
                    OriginId::returned(site, (i - actuals.len() - 1) as u32, group == 0)
                }
            }
        }
    }
}
