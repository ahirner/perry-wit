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
    Field(usize, Selector),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Payload {
    Plain(Datum),
    Reference(crate::engine::types::Ty, usize),
}

#[derive(Default)]
pub(super) struct Interface(pub(super) Vec<(PortId, Payload)>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Interface {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(self.0@==other.0@)))]
    pub(super) fn same(&self, other: &Self) -> bool {
        proof_decl! {
            broadcast use vstd::std_specs::vec::lemma_vec_obeys_view_eq;
            assert(vstd::laws_eq::obeys_view_eq::<Vec<(PortId,Payload)>>());
            reveal(vstd::laws_eq::obeys_view_eq);
        }
        self.0 == other.0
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
    #[cfg_attr(verus_keep_ghost,verus_spec(i=>requires old(self).valid(),ensures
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
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec),verus_spec(returns self.name()))]
    fn name(self) -> (u32, u32) {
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

type Atom = (u32, u32, (u32, u32));
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Datum {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec),verus_spec(returns self.atom()))]
    fn atom(self) -> Atom {
        match self {
            Self::Value(v) => {
                let (tag, data) = match v.origin {
                    Provenance::Scalar => (0, (0, 0)),
                    Provenance::Missing => (1, (0, 0)),
                    Provenance::Open => (2, (0, 0)),
                    Provenance::Object(o) => (3, o.0),
                    Provenance::Key(k) => (4, k.name()),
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(rows).valid(t),old(names).valid(),
        ensures old(rows).steady(*final(rows)),old(rows).ready==final(rows).ready,old(names).objects@.is_prefix_of(final(names).objects@),
            Self::dependencies(*old(rows),*final(rows),*final(names),roots@,formals,reader),
            owned(*old(rows),*final(rows),reader), subscribed(*final(rows),roots@,roots@.len(),reader),final(names).valid(),out.fits(returns(roots@),final(names).objects@.len()),
            old(names).objects@.len()==0 ==> out.rooted(final(names).objects@.len()),out.captures(*final(rows),*final(names),roots@,formals,reader)))]
    pub(super) fn observe(
        rows: &mut Transfer,
        roots: &[(u32, Slot)],
        names: &mut Names,
        formals: usize,
        reader: Reader,
        t: &TypeTable,
    ) -> Self {
        let mut output = Self(Vec::new());
        proof_decl! {
            let ghost h=old(rows).history();
            assert(values(output.0@,names.objects@) =~= ISet::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            owned(*old(rows),*rows,reader),old(rows).steady(*rows),old(rows).ready==rows.ready,old(names).objects@.is_prefix_of(names.objects@),output.fits(returns(roots@),names.objects@.len()),
            subscribed(*rows,roots@,j as nat,reader),old(names).objects@.len()==0 ==> introduced(output.0@,names.objects@.len()),
            Query::args(h,roots@.take(j as int)).tracks(*old(rows),*rows,reader),
            Query::args(h,roots@.take(j as int)).seen(output.0@,*names,*rows,reader)
        ))]
        for j in 0..roots.len() {
            let (reg, at) = roots[j];
            proof_decl! {
                assert(roots@.take(j+1).drop_last() =~= roots@.take(j as int));
            }
            rows.subscribe(Node::Slot(at), reader, t);
            output.row(&mut rows.index, at, PortId::Register(reg), names, t);
        }
        let mut i = 0;
        proof_decl! {let ghost start=Query::args(h,roots@);}
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            owned(*old(rows),*rows,reader),old(rows).steady(*rows),old(rows).ready==rows.ready,old(names).objects@.is_prefix_of(names.objects@),output.fits(returns(roots@),names.objects@.len()),
            subscribed(*rows,roots@,roots@.len(),reader),old(names).objects@.len()==0 ==> introduced(output.0@,names.objects@.len()),
            start.scan(h,names.objects@.take(i as int),formals).tracks(*old(rows),*rows,reader),
            i<=names.objects@.len(),start.scan(h,names.objects@.take(i as int),formals).seen(output.0@,*names,*rows,reader),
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
                owned(*old(rows),*rows,reader),old(rows).steady(*rows),old(rows).ready==rows.ready,old(names).objects@.is_prefix_of(names.objects@),output.fits(returns(roots@),names.objects@.len()),
            subscribed(*rows,roots@,roots@.len(),reader),old(names).objects@.len()==0 ==> introduced(output.0@,names.objects@.len()),
                i<names.objects@.len(),xs==names.objects@.take(i as int),names.objects@[i as int]==o,cursor<=w.len(),
                g.fields(h,i,formals,w.take(cursor as int)).tracks(*old(rows),*rows,reader),
                g.fields(h,i,formals,w.take(cursor as int)).seen(output.0@,*names,*rows,reader),
                decreases usize::MAX-cursor))]
            while let Some(Fact::Site(Access {
                property: p,
                port: Port::Write(slot),
                ..
            })) = rows
                .index
                .next(Node::Object(Object::Local(o)), &mut cursor, t)
            {
                proof_decl! {
                    assert(w.take(cursor as int).drop_last() =~= w.take(cursor-1));
                }
                if i < formals && slot.0.0 == u32::MAX - 1 {
                    continue;
                }
                rows.subscribe(Node::Slot(slot), reader, t);
                output.row(&mut rows.index, slot, PortId::Field(i, p), names, t);
            }
            proof_decl! {
                assert(names.objects@.take(i+1).drop_last() =~= xs);
                assert(cursor==w.len());
                assert(g.fields(h,i,formals,w).seen(output.0@,*names,*rows,reader));
            }
            i += 1;
        }
        proof_decl! {
            if old(names).objects@.len()==0 {
                assert forall |i:usize| i<names.objects@.len() implies #[trigger] crate::law::reachable(edges(output.0@),i) by {
                    trace(output.0@,i);
                }
            }
        }
        output
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(index).valid(t),old(names).valid(),covered(old(self).0@,old(names).objects@.len()),
        port.parent() matches Some(j) ==> j<old(names).objects@.len(),
        ensures old(index).same(*final(index)),final(names).valid(),old(names).objects@.is_prefix_of(final(names).objects@),
        covered(final(self).0@,final(names).objects@.len()),
        introduced(old(self).0@,old(names).objects@.len()) ==> introduced(final(self).0@,final(names).objects@.len()),
        forall |i:int| 0<=i<final(self).0@.len() ==> (#[trigger] final(self).0@[i]).0==if i<old(self).0@.len(){old(self).0@[i].0}else{port},
        values(final(self).0@,final(names).objects@)==values(old(self).0@,old(names).objects@).union(loads(port,history(old(index)@,Node::Slot(at))))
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
            assert(s.union(loads(port,r.take(0))) =~= s);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            old(index).same(*index),names.valid(),old(names).objects@.is_prefix_of(names.objects@),
            introduced(old(self).0@,old(names).objects@.len()) ==> introduced(self.0@,names.objects@.len()),
            covered(self.0@,names.objects@.len()),cursor<=r.len(),self.0@.len()>=old(self).0@.len(),
            forall |i:int| 0<=i<self.0@.len() ==> (#[trigger] self.0@[i]).0==if i<old(self).0@.len(){old(self).0@[i].0}else{port},
            values(self.0@,names.objects@)==s.union(loads(port,r.take(cursor as int))),
            decreases usize::MAX-cursor))]
        while let Some(Fact::Publish(_, d)) = index.next(Node::Slot(at), &mut cursor, t) {
            proof_decl! { let ghost prev=names.objects@; }
            let x = match d {
                Datum::Value(super::Value {
                    ty,
                    origin: Provenance::Object(o),
                }) => Payload::Reference(ty, names.bind(o)),
                _ => Payload::Plain(d),
            };
            proof_decl! {
                let ghost k=cursor-1;
                assert(r[k]==Fact::Publish(at,d));
                let ghost b=self.0@;
                let ghost y=b.push((port,x));
                if introduced(b,prev.len()) {
                    assert forall |i:usize| i<names.objects@.len() implies #[trigger] earlier(y,i) by {
                        if i<prev.len() {
                            assert(earlier(b,i));
                            let j=choose |j:int| 0<=j<b.len() && link(b[j],i);
                            assert(link(y[j],i));
                        } else {
                            assert(link(y[b.len() as int],i));
                        }
                    }
                }
                more(self.0@,prev,names.objects@,port,d,x,r.take(k),at);
                assert(old(names).objects@.is_prefix_of(names.objects@));
                assert(s.union(loads(port,r.take(k))).insert((port,d)) =~= s.union(loads(port,r.take(k+1))));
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
            fields@==if input {seq![]}else{field_links(b.take(j as int),names@,objects@,store.atoms@)},
            generated(old(q)@,q@,|z:Facts|t.delivered(b.take(j as int),store.atoms@,z))
        ))]
        for j in 0..self.0.len() {
            let (p, x) = self.0[j];
            proof_decl! { let ghost m=store.atoms@; let ghost a=q@;assert(t.legal(p)); }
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
                PortId::Field(i, property) => {
                    let n = u32::try_from(store.atoms.len()).ok()?;
                    let id = *store.atoms.entry(value.atom()).or_insert(n);
                    let slot = Slot((u32::MAX - if input { 1 } else { 2 }, id));
                    if let (false, Payload::Reference(_, k)) = (input, x) {
                        fields.push((names[k], slot));
                    }
                    q.push(Fact::Site(Access {
                        object: Object::Local(objects[i]),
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
                assert(a.subset_of(ISet::full()));
                assert(t.delivered(b.take(j as int),m,ISet::full()));
                if !input {t.linked(b,j as int,m,store.atoms@,names@);}
                assert forall |z:Facts| #[trigger] q@.subset_of(z) <==>
                    old(q)@<=z && t.delivered(b.take(j+1),store.atoms@,z) by {
                    t.append(b,j as int,m,store.atoms@,z);
                    assert(q@<=z <==> (a<=z && t.sends(p,value,store.atoms@,z)));
                }
            }
        }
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
            && o==OriginId((u32::MAX,old(self).source@.len() as u32)) && !old(self).knows(o) && final(self).knows(o) && final(self).home(o)==old(self).home(origin),
        forall |p:OriginId| #[trigger] old(self).knows(p) ==> final(self).knows(p) && final(self).home(p)==old(self).home(p)
    ))]
    pub(super) fn fresh(&mut self, origin: OriginId) -> Option<OriginId> {
        let id = u32::try_from(self.source.len()).ok()?;
        if origin.0.0 == u32::MAX && origin.0.1 >= id {
            return None;
        }
        self.source.push(origin);
        let y = OriginId((u32::MAX, id));
        proof_decl! {
            let ghost p=old(self).source@;
            let ghost q=self.source@;
            assert(closed(q));
            assert forall |o:OriginId| #[trigger] old(self).knows(o) implies
                self.knows(o) && self.home(o)==old(self).home(o) by {
                more_names(p,q,o,p.len());
                if o.0.0==u32::MAX && step(p,o,p.len())!=step(p,o,p.len()+1) {
                    relay(p,o);
                }
                more_names(p,q,o,q.len());
            }
            relay(q,y);
        }
        Some(y)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(),alias.0.0==u32::MAX,old(self).knows(alias),old(self).knows(parent),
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
        while x.0.0 == u32::MAX {
            left = left.checked_sub(1)?;
            x = *refs.get(x.0.1 as usize)?;
        }
        Some(x)
    }
}
