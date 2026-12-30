use super::{
    HashMap, InstanceId, Reader, Slot, TypeTable,
    agenda::Agenda,
    fact::{Datum, Fact},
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

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Payload {
    Plain(Datum),
    Reference(crate::engine::types::Ty, usize),
}

#[derive(Default)]
pub(super) struct Interface(pub(super) Vec<(PortId, Payload)>);

pub(super) type Word = (
    (usize, Option<(u32, u32)>),
    (u32, (u32, u32)),
    (usize, u32),
    Option<Atom>,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
            Payload::Plain(d) => ((position, destination), property, (0, 0), Some(d.atom())),
            Payload::Reference(ty, i) => ((position, destination), property, (i, ty.0), None),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Interface {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==stamp(self.0@),
        forall |b:Batch| #[trigger] stamp(b)==out@ ==> b==self.0@))]
    pub(super) fn signature(&self, spare: &mut Vec<Word>) -> Vec<Word> {
        let mut words = Vec::new();
        if spare.len() < self.0.len() {
            words = Vec::with_capacity(self.0.len());
        } else {
            std::mem::swap(&mut words, spare);
            words.clear();
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant words@.len()==i,
            forall |j:int| 0<=j<i ==> #[trigger] words@[j]==stamp(self.0@)[j]))]
        for i in 0..self.0.len() {
            let (port, payload) = self.0[i];
            words.push(port.word(payload));
        }
        proof_decl! {
            assert(words@=~=stamp(self.0@));
            assert forall |b:Batch| #[trigger] stamp(b)==words@ implies b==self.0@ by {
                assert(b=~=self.0@) by {
                    assert forall |k:int| 0<=k<b.len() implies #[trigger] b[k]==self.0@[k] by {
                        assert(stamp(b)[k]==words@[k]);
                        separate(b[k],self.0@[k]);
                    }
                }
            }
        }
        words
    }
}

pub(super) struct Names {
    pub(super) objects: Vec<OriginId>,
    pub(super) ids: HashMap<(u32, u32), usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Names {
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
            Self::Argument(i) => (1, i),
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
impl Datum {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.atom()))]
    pub(super) fn atom(self) -> Atom {
        match self {
            Self::Value(v) => {
                let (tag, data) = match v.origin {
                    Provenance::Scalar => (0, (0, 0)),
                    Provenance::Missing => (1, (0, 0)),
                    Provenance::Open => (2, (0, 0)),
                    Provenance::Object(o) => (3, o.0),
                    Provenance::Key(k) => (4, k.name()),
                    Provenance::Inherited(id, name) => (6, (id, name.0)),
                };
                (tag, v.ty.0, data)
            }
            Self::Descriptor(part, key) => (5, part as u32, key.name()),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec,open),verus_spec(returns self.object()))]
    pub(super) fn object(self) -> Option<OriginId> {
        match self {
            Self::Value(super::Value {
                origin: Provenance::Object(o),
                ..
            }) => Some(o),
            _ => None,
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec,open),verus_spec(returns self.on(o)))]
    pub(super) fn on(self, o: OriginId) -> Self {
        match self {
            Self::Value(v) => Self::Value(super::Value {
                origin: Provenance::Object(o),
                ..v
            }),
            _ => self,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Interface {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(rows).valid(t),old(names).valid(),
        ensures old(names).objects@.is_prefix_of(final(names).objects@),
            final(self).observed(*old(rows),*final(rows),*final(names),roots@,formals,reader),
            final(self).fits(false,final(names).objects@.len()),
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
            assert(values(self.0@,names.objects@) =~= seq![]);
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
            let ghost u=values(self.0@,names.objects@);
            assert(self.0@.is_prefix_of(self.0@));
            assert forall |y:Objects| y.len()>=names.objects@.len() implies
                #[trigger] values(self.0@,y)==transport(u,*names,y) by {
                assert(values(self.0@,y)=~=transport(u,*names,y));
            }
        }
        proof_decl! {self.widen(returns(roots@),names.objects@.len(),names.objects@.len());}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(index).valid(t),old(names).valid(),covered(old(self).0@,old(names).objects@.len()),
        port.parent(0) matches Some(j) ==> j<old(names).objects@.len(),
        ensures old(index).same(*final(index)),final(names).valid(),old(names).objects@.is_prefix_of(final(names).objects@),
        covered(final(self).0@,final(names).objects@.len()),
        forall |a:nat| introduced(old(self).0@,a,old(names).objects@.len()) ==> #[trigger] introduced(final(self).0@,a,final(names).objects@.len()),
        forall |i:int| 0<=i<final(self).0@.len() ==> (#[trigger] final(self).0@[i]).0==if i<old(self).0@.len(){old(self).0@[i].0}else{port},
        values(final(self).0@,final(names).objects@)==values(old(self).0@,old(names).objects@)+loads(port,history(old(index)@,Node::Slot(at)))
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
            let ghost s=values(old(self).0@,old(names).objects@);
            assert(s+loads(port,r.take(0)) =~= s);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            old(index).same(*index),names.valid(),old(names).objects@.is_prefix_of(names.objects@),
            forall |a:nat| introduced(old(self).0@,a,old(names).objects@.len()) ==> #[trigger] introduced(self.0@,a,names.objects@.len()),
            covered(self.0@,names.objects@.len()),cursor<=r.len(),self.0@.len()>=old(self).0@.len(),
            forall |i:int| 0<=i<self.0@.len() ==> (#[trigger] self.0@[i]).0==if i<old(self).0@.len(){old(self).0@[i].0}else{port},
            values(self.0@,names.objects@)==s+loads(port,r.take(cursor as int)),
            decreases usize::MAX-cursor))]
        while let Some(Fact::Publish(_, d)) = index.next(Node::Slot(at), &mut cursor, t) {
            proof_decl! { let ghost prev=names.objects@; }
            let x = match d {
                Datum::Value(super::Value {
                    ty,
                    origin: Provenance::Object(o),
                }) if !o.shared() => Payload::Reference(ty, names.bind(o)),
                _ => Payload::Plain(d),
            };
            proof_decl! {
                let ghost k=cursor-1;
                assert(r[k]==Fact::Publish(at,d));
                let ghost b=self.0@;
                let ghost y=b.push((port,x));
                assert forall |a:nat| introduced(old(self).0@,a,old(names).objects@.len()) implies #[trigger] introduced(y,a,names.objects@.len()) by {
                    assert(introduced(b,a,prev.len()));
                    assert forall |i:usize,z:Batch| a<=i<names.objects@.len() && y.is_prefix_of(z)
                        implies #[trigger] crate::law::reachable(edges(z,a),i) by {
                        z.lemma_prefix_index_eq(y);
                        assert(b.is_prefix_of(z));
                        if i>=prev.len() {
                            assert(z[b.len() as int]==(port,x));
                            crate::law::follow(edges(z,a),port.parent(a),i);
                        }
                    }
                }
                broadcast use Seq::<_>::lemma_push_map_commute,Seq::<_>::lemma_prefix_index_eq;
                assert(values(b,names.objects@)=~=values(b,prev));
                assert(old(names).objects@.is_prefix_of(names.objects@));
                assert((s+loads(port,r.take(k))).push((port,d)) =~= s+loads(port,r.take(k+1)));
            }
            self.0.push((port, x));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(store).valid(),self.fits(exits.is_some(),objects@.len()),exits is Some ==> names@.len()==objects@.len(),
        ensures old(store).extends(*final(store)),out is None ==> final(store).full(),
            out is Some ==> self.sent(dst,exits,objects@,*final(store),old(q)@,final(q)@),
            out matches Some(v) ==> v@==if exits is Some {self.links(names@,objects@,*final(store))}else{seq![]}))]
    pub(super) fn send(
        &self,
        dst: InstanceId,
        exits: Option<[Slot; 3]>,
        objects: &[OriginId],
        names: &[OriginId],
        store: &mut Store,
        q: &mut Agenda,
    ) -> Option<Vec<(OriginId, Slot)>> {
        let mut fields = Vec::new();
        let input = exits.is_none();
        proof_decl! {let ghost t=Target{frame:dst,exits,x:objects@};let ghost b=self.0@;}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant old(store).extends(*store),
            forall |m:Atoms| #[trigger] store.atoms@.submap_of(m) ==> {
                &&& fields@==if input {seq![]}else{field_links(b.take(j as int),names@,objects@,m)}
                &&& t.produces(values(b.take(j as int),t.x),m,old(q)@,q@)
            }
        ))]
        for j in 0..self.0.len() {
            let (p, x) = self.0[j];
            proof_decl! { let ghost m=store.atoms@; }
            let value = match x {
                Payload::Reference(ty, i) => Datum::Value(super::Value {
                    ty,
                    origin: Provenance::Object(objects[i]),
                }),
                Payload::Plain(v) => v,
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
                    if let (false, Payload::Reference(_, k)) = (input, x) {
                        fields.push((names[k], slot));
                    }
                    let (object, group) = match destination {
                        Some(o) => (o, objects[i].0.0),
                        None => (objects[i], 0),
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
            match value {
                Datum::Descriptor(part, key) => q.push(Fact::Declare(at, part, key)),
                _ => q.push(Fact::Publish(at, value)),
            }
            proof_decl! {
                assert(m.submap_of(store.atoms@));
                assert(indexed(store.atoms@));
                vstd::map_lib::lemma_submap_of_trans(old(store).atoms@,m,store.atoms@);
                assert(old(store).extends(*store));
                let ghost n=store.atoms@;
                if p is Field {assert(n.contains_key(value.atom()));}
                assert forall |u:Atoms| #[trigger] n.submap_of(u) implies {
                    &&& fields@==if input {seq![]}else{field_links(b.take(j+1),names@,objects@,u)}
                    &&& t.produces(values(b.take(j+1),t.x),u,old(q)@,q@)
                } by {
                    broadcast use Seq::<_>::lemma_push_map_commute,Seq::<_>::lemma_filter_push;
                    vstd::map_lib::lemma_submap_of_trans(m,n,u);
                    if p is Field {assert(u.dom().contains(value.atom()));assert(u[value.atom()]==n[value.atom()]);}
                    assert(b.take(j+1)==b.take(j as int).push(b[j as int]));assert(b.take(j+1)[j as int]==(p,x));
                    assert forall |z:Facts| #[trigger] q@.subset_of(z) <==>
                        old(q)@<=z && values(b.take(j+1),t.x).all(|e:(PortId,Datum)|t.sends(e.0,e.1,u,z)) by {
                        crate::law::extend(values(b.take(j as int),t.x),(p,value),|e:(PortId,Datum)|t.sends(e.0,e.1,u,z));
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
    pub(super) source: Vec<OriginId>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Store {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.valid(),out.source@.len()==0))]
    pub(super) fn new() -> Self {
        Self {
            atoms: HashMap::default(),
            source: Vec::new(),
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(),ensures
        final(self).atoms==old(self).atoms,final(self).valid(),old(self).source@.is_prefix_of(final(self).source@),
        out.is_none()==(!old(self).knows(origin)||old(self).source@.len()>u32::MAX),
        out matches Some(o) ==> final(self).source@==old(self).source@.push(origin)
            && o==OriginId((if shared {(u32::MAX-1) as u32}else{u32::MAX},old(self).source@.len() as u32)) && !old(self).knows(o) && final(self).knows(o) && final(self).home(o)==old(self).home(origin),
        forall |p:OriginId| #[trigger] old(self).knows(p) ==> final(self).knows(p) && final(self).home(p)==old(self).home(p)
    ))]
    pub(super) fn fresh(&mut self, origin: OriginId, shared: bool) -> Option<OriginId> {
        let id = u32::try_from(self.source.len()).ok()?;
        if origin.forwarded() && origin.0.1 >= id {
            return None;
        }
        self.source.push(origin);
        let y = OriginId((if shared { u32::MAX - 1 } else { u32::MAX }, id));
        proof_decl! {
            let ghost p=old(self).source@;
            let ghost q=self.source@;
            assert(closed(q));
            assert forall |o:OriginId| #[trigger] old(self).knows(o) implies
                self.knows(o) && self.home(o)==old(self).home(o) by {
                more_names(p,q,o,p.len());
                if o.forwarded() && step(p,o,p.len())!=step(p,o,p.len()+1) {
                    relay(p,o);
                }
                more_names(p,q,o,q.len());
            }
            relay(q,y);
        }
        Some(y)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(),alias.forwarded(),old(self).knows(alias),old(self).knows(parent),
        ensures final(self).valid(),final(self).atoms==old(self).atoms,
            final(self).source@==old(self).source@.update(alias.0.1 as int,parent),
            final(self).same_producer(alias,parent)
    ))]
    pub(super) fn rebind(&mut self, alias: OriginId, parent: OriginId) {
        self.source[alias.0.1 as usize] = parent;
        proof_decl! { relay(self.source@,alias); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OriginId {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==owner(refs@,self)))]
    pub(super) fn original(self, refs: &[Self]) -> Option<Self> {
        let mut x = self;
        let mut left = refs.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant step(refs@,x,left as nat)==owner(refs@,self),decreases left))]
        while x.forwarded() {
            left = left.checked_sub(1)?;
            x = *refs.get(x.0.1 as usize)?;
        }
        Some(x)
    }
}
