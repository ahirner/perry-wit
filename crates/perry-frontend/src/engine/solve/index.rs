use super::dependencies::Dependencies;
use super::fact::Datum;
use super::property::Part;
use super::root::{Addressing, RegisterPlan};
use super::{
    HashMap, Idx, Slot,
    agenda::Agenda,
    fact::Fact,
    log::Log,
    member::{Access, Object, Port},
    property::{Property, Provenance, Selector, Value},
};
use super::{InstanceId, Reader};
use crate::engine::postings::Offsets;
use crate::engine::types::{
    Aggregate, Body, Cell, Child, Columns, Fields, Filter, Need, Projection, Recipes, Site,
    Storage, Ty, TyKind, TypeTable, extend_types,
};
use perry_mir::{Carrier, worklist::Worklist};
use pliron::r#type::TypeHandle;
use std::rc::Rc;

pub(super) struct Resolved {
    ty: Ty,
    handle: TypeHandle,
    addressing: Addressing,
}
pub(super) type Handles = HashMap<(u32, u32), Resolved>;

type Bucket = ((u32, u32), u64);
pub(super) struct Lifetimes {
    confined: Vec<bool>,
    deferred: Vec<bool>,
}

pub(super) struct Checks {
    arms: Vec<Ty>,
    kept: Vec<bool>,
    known: HashMap<Bucket, (Aggregate, bool)>,
    fields: super::root::Directories,
    recipes: Rc<Recipes>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Object {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec),verus_spec(returns self.writers()))]
    fn writers(self) -> Bucket {
        match self {
            Object::Local(id) => (id.0, MEMBERS + 1),
            Object::Exposed => ((0, 0), EXPOSED + 1),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Node {
    Slot(Slot),
    Object(Object),
}

#[derive(Clone, Copy)]
pub(super) enum Query {
    Layout,
    Changed(usize),
    Escape(bool),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Node {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec),verus_spec(returns self.frame()))]
    fn frame(self) -> Option<u32> {
        match self {
            Self::Slot(i) if i.0.1 != u32::MAX => Some(i.0.0),
            Self::Object(Object::Local(o)) => Some(o.0.0),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(returns visible(self,returns)))]
    fn exposed(self, returns: bool) -> bool {
        match self {
            Self::Object(o) => matches!(o, Object::Exposed),
            Self::Slot(i) => {
                u32::MAX - 4 <= i.0.1 && i.0.1 <= u32::MAX - if returns { 2 } else { 3 }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec),verus_spec(returns self.bucket()))]
    fn bucket(self) -> Bucket {
        match self {
            Self::Slot(i) => (i.0, 0),
            Self::Object(o) => o.writers(),
        }
    }
}

enum Initial {
    List(Cell),
    Record(Columns),
}

type Positions = HashMap<Bucket, Offsets>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Evidence {
    Pending,
    One(Value),
    Mixed,
}

/// Each fact has one stable offset, even when both exact and wildcard lookups need it.
pub(super) struct Index {
    entries: Log<Fact>,
    positions: Positions,
}

const MEMBERS: u64 = 4;
const EXPOSED: u64 = 6;
// The low three bits belong to the port and address space.
const STRIDE: u64 = 8;
const COMPUTED: u64 = STRIDE;
const TEXT: u64 = 2 * STRIDE;
const RANGE: u64 = STRIDE * (u32::MAX as u64 + 1);
const SYMBOL: u64 = TEXT + RANGE;
const ITEM: u64 = SYMBOL + RANGE;

impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures match out {
        None=>owner(self).is_none(),
        Some((x,y))=>owner(self)==Some(x) && dependency(self)==y,
    }))]
    fn relation(self) -> Option<(Node, Option<Node>)> {
        match self {
            Self::Publish(slot, d) => {
                let target = match d {
                    Datum::Value(v) => match v.identity() {
                        Some(o) => Some(Node::Object(o)),
                        None => None,
                    },
                    Datum::Descriptor(..) => None,
                };
                Some((Node::Slot(slot), target))
            }
            Self::Site(Access {
                object,
                port: Port::Write(source),
                ..
            }) => Some((Node::Object(object), Some(Node::Slot(source)))),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.lane()))]
    fn lane(self) -> Bucket {
        match self {
            Self::Publish(i, _) => (i.0, 0),
            Self::Consume(i, _) => (i.0, 1),
            Self::Declare(i, ..) => (i.0, 2),
            Self::Site(a) => {
                let (group, base) = match a.object {
                    Object::Local(id) => (id.0, MEMBERS),
                    Object::Exposed => ((0, 0), EXPOSED),
                };
                (group, base + matches!(a.port, Port::Write(_)) as u64)
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.key(t)))]
    fn offset(self, t: &TypeTable) -> u64 {
        let Self::Site(a) = self else {
            return 0;
        };
        let key = match a.property {
            Selector::Member(_, key)
            | Selector::Own(_, key)
            | Selector::Has(key)
            | Selector::Absent(key)
            | Selector::Reconfigured(key) => key,
            _ => return COMPUTED,
        };
        match key {
            Property::Field(id) => match perry_mir::array_index(t.bytes(id)) {
                Some(i) => ITEM + STRIDE * i as u64,
                None => TEXT + STRIDE * id.index() as u64,
            },
            Property::Item(i) => ITEM + STRIDE * i as u64,
            Property::Symbol(id) => SYMBOL + STRIDE * id.index() as u64,
            _ => COMPUTED,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires hash_map_inv(m),ensures out@ == offsets(m@,k)))]
fn lookup(m: &Positions, k: Bucket) -> &[usize] {
    match m.get(&k) {
        Some(list) => list.as_slice(),
        None => &[],
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(v=>requires hash_map_inv(m),ensures
    forall |p:Row,t:&TypeTable| #[trigger] indexed(p,m@,t) ==> sorted(p,v@) && v@.map_values(|i:usize|p[i as int])==history(p,n)))]
fn postings(m: &Positions, n: Node) -> &[usize] {
    proof_decl! {
        reveal(indexed);
        assert forall |p:Row,t:&TypeTable| #[trigger] indexed(p,m@,t) implies {
            let v=offsets(m@,n.bucket());
            sorted(p,v) && v.map_values(|i:usize|p[i as int])==history(p,n)
        } by {
            assert((|a:Fact|a.posts(t,n.bucket())) =~= (|a:Fact|owner(a)==Some(n)));
        }
    }
    lookup(m, n.bucket())
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires hash_map_inv(old(m)),ensures hash_map_inv(final(m)),appended(old(m)@,final(m)@,k,i)))]
fn append(m: &mut Positions, k: Bucket, i: usize) {
    m.entry(k).or_insert(Offsets::empty()).push(i);
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Index {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@.len()==0, forall |t:&TypeTable| #[trigger] out.valid(t)))]
    pub(super) fn empty() -> Self {
        proof_decl! {reveal(indexed);reveal(Seq::filter);}
        Self {
            entries: Log::default(),
            positions: HashMap::default(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires hash_map_inv(m),ensures out.0==a.key(t),
        forall |p:Row| #[trigger] indexed(p,m@,t)==>selected(p,|b:Fact|a.candidate(t,b),out.1@,out.2@)))]
    fn partners<'a>(m: &'a Positions, a: Fact, t: &TypeTable) -> (u64, &'a [usize], &'a [usize]) {
        let start = a.offset(t);
        let (g, side) = a.lane();
        let other = if side == 0 || side == MEMBERS || side == EXPOSED {
            side + 1
        } else {
            side - 1
        };
        let (x, y) = if side == 2 {
            (&[] as &[usize], &[] as &[usize])
        } else if start <= COMPUTED {
            (lookup(m, (g, other)), &[] as &[usize])
        } else {
            (
                lookup(m, (g, start + other)),
                lookup(m, (g, COMPUTED + other)),
            )
        };
        proof_decl! {reveal(indexed);reveal(Fact::candidate);}
        (start, x, y)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(fresh=>requires old(self).valid(t),
        ensures old(self).recorded(*final(self),a,fresh,*old(q),*final(q),t)))]
    pub(super) fn record(&mut self, a: Fact, q: &mut Agenda, t: &TypeTable) -> Option<usize> {
        let n = self.entries.len();
        if !self.entries.insert(a) {
            return None;
        }
        let (g, side) = a.lane();
        let (start, x, y) = Self::partners(&self.positions, a, t);
        proof_decl! {
            let ghost p=old(self)@;
            let ghost accept=|b:Fact|a.candidate(t,b);
            assert(p.take(0) =~=Seq::<Fact>::empty());
            reveal(Seq::filter);
            let ghost mut pos=0int;
        }
        emit(q, a, a, t);
        let (mut i, mut j) = (0, 0);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant 0<=pos<=p.len(),cursor(x@,i as int,pos),cursor(y@,j as int,pos),
                partners(p.take(pos),a,t).len()==i+j,image(t,a,facts(p.take(pos)),old(q)@,q@),
                q.size()==old(q).size()+deliveries(p.take(pos),a,t)<=old(q).size()+unary(a)+i+j,
                self.entries@.items == p.push(a),self.entries@.offers==old(self).entries@.offers+1,
                self.entries@.reads == old(self).entries@.reads + partners(p.take(pos),a,t),
            decreases x.len()-i + (y.len()-j),
        ))]
        while i < x.len() || j < y.len() {
            proof_decl! { let ghost u=i as int; let ghost v=j as int; }
            let at = if j == y.len() || (i < x.len() && x[i] < y[j]) {
                let k = x[i];
                i += 1;
                k
            } else {
                let k = y[j];
                j += 1;
                k
            };
            proof_decl! {
                gap(p,t,a,x@,y@,u,v,pos,at as int,old(q)@,q@);
                assert(accept(p[at as int]));
                let ghost prev=q@;
            }
            let b = self.entries.read(at);
            emit(q, a, b, t);
            proof_decl! {
                p.lemma_take_succ_push(at as int);
                assert forall |c:Facts| #[trigger] q@.subset_of(c) <==> (old(q)@<=c && crate::fact::covers(t,a,facts(p.take(at+1)),c))
                    by {assert(prev.subset_of(c) <==> (old(q)@<=c && crate::fact::covers(t,a,facts(p.take(at as int)),c)));}
                pos=at+1;
            }
        }
        proof_decl! {
            gap(p,t,a,x@,y@,i as int,j as int,pos,p.len() as int,old(q)@,q@);
        }
        append(&mut self.positions, (g, side), n);
        proof_decl! { let ghost mid=self.positions@; }
        if start != 0 {
            append(&mut self.positions, (g, start + side), n);
        }
        proof_decl! { old(self).update(*self,a,mid,t); }
        Some(i + j)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self@.len()))]
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).valid(t),start<=old(self)@.len(),old(ready).sound(),
        ensures old(self)@==final(self)@,final(self).valid(t),old(self).probes()==final(self).probes(),
          old(ready)@<=final(ready)@,final(ready).sound(),
          rescan(start as nat,final(self)@.len(),frames,final(self).reads().len()-old(self).reads().len()),
          invalidates(old(self)@.take(start as int),old(self)@,t,frames,final(ready)@)
    ))]
    pub(super) fn invalidate(
        &mut self,
        start: usize,
        frames: usize,
        ready: &mut Worklist<Reader>,
        t: &TypeTable,
    ) {
        let n = self.entries.len();
        if frames == 0 || start == n {
            return;
        }
        let (_checks, changed) = self.check(t, Query::Changed(start));
        proof_decl! {
            let ghost p=self@;
            let ghost m=self.positions@;
            let ghost clean=policy(m,_checks.kept@,Query::Changed(start));
            assert(unchanged(p,t,start as int,clean));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self@==p,self.valid(t),self.probes()==old(self).probes(),self.reads().len()==old(self).reads().len()+n+j,
            ready.sound(),old(ready)@<=ready@,
            forall |h:int| 0<=h<j ==> (owner(p[#[trigger] changed@[h] as int]) matches Some(x) ==> x.frame() matches Some(i) ==> i<frames ==>
                ready@.contains(Reader::Body(InstanceId(i))))
        ))]
        for j in 0..changed.len() {
            if let Some((source, _)) = self.entries.read(changed[j]).relation() {
                if let Some(frame) = source.frame() {
                    if (frame as usize) < frames {
                        ready.insert(Reader::Body(InstanceId(frame)));
                    }
                }
            }
        }
        proof_decl! {
            assert forall |x:Node| (x.frame() matches Some(i) && i<frames && !ready@.contains(Reader::Body(InstanceId(i))))
                implies #[trigger] clean(x) by {
                if !clean(x) {
                    let j=ids(m,x)[0] as int;
                    assert(owner(p[j])==Some(x));
                    assert(changed@.contains(j as usize));
                    let h=changed@.index_of(j as usize);
                    assert(changed@[h]==j);
                }
            }
            assert forall |i:Slot| i.0.0<frames && i.0.1!=u32::MAX &&
                !(#[trigger] ready@.contains(Reader::Body(InstanceId(i.0.0))))
                implies unchanged_slot(p.take(start as int),p,i,t) by {
                unchanged_choice(p,t,start as int,clean,i);
            }
            assert forall |o:crate::relation::OriginId| o.0.0<frames &&
                !(#[trigger] ready@.contains(Reader::Body(InstanceId(o.0.0))))
                implies lifetime(p.take(start as int),Object::Local(o),t)==lifetime(p,Object::Local(o),t) by {
                steady_lifetime(p,t,start as int,clean,Object::Local(o),true);
                steady_lifetime(p,t,start as int,clean,Object::Local(o),false);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),
        ensures final(self).valid(t),old(self)@==final(self)@,forall |c:Checks| #[trigger] c.current(*old(self),t) ==> c.current(*final(self),t),
            old(self).same(*final(self)),
            !(query is Layout) ==> old(self).probes()==final(self).probes(),
           out.1@.len()<=old(self)@.len(),
           !(query is Layout) ==> final(self).reads().len()==old(self).reads().len()+old(self)@.len(),
           match query {
              Query::Layout=>out.0.current(*final(self),t),
              Query::Changed(k)=>out.0.clean(*final(self),t,k,out.1@),
              Query::Escape(_)=>out.0.solves(*old(self),t,query)
           }
    ))]
    pub(super) fn check(&mut self, t: &TypeTable, query: Query) -> (Checks, Vec<usize>) {
        let n = self.entries.len();
        let mut graph = Dependencies::new(n);
        let mut recipes = Recipes::default();
        let mut checks = Checks {
            recipes: Rc::new(Recipes::default()),
            arms: Vec::new(),
            known: HashMap::default(),
            fields: HashMap::default(),
            kept: Vec::new(),
        };
        proof_decl! {
            let ghost p=self@;
            let ghost m=self.positions@;
            partition(p,m,t);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self@==p,self.positions@==m,self.valid(t),checks.exact(p,t),
            query is Layout ==> catalog(p,t,&recipes,i as int),
            !(query is Layout) ==> self.probes()==old(self).probes(),!(query is Layout) ==> self.reads().len()==old(self).reads().len()+i,
            graph.valid(),graph.size()==n,graph.links()<=if query is Changed {2*i} else {i as int},
            forall |b:Seq<bool>| #[trigger] graph.admits(b) <==> allowed(p,t,m,b,i as int,query)
        ))]
        for i in 0..n {
            let f = self.entries.read(i);
            if let (
                Query::Layout,
                Fact::Publish(
                    _,
                    Datum::Value(Value {
                        ty,
                        origin: Provenance::Object(origin),
                    }),
                ),
            ) = (query, f)
            {
                let k = t.kind(ty);
                if matches!(k, TyKind::ListLiteral | TyKind::RecordLiteral(_)) {
                    let child = Child { origin, ty };
                    if !recipes.contains_key(&child.address()) {
                        let found = self.entries.project(
                            &self.positions,
                            Object::Local(origin),
                            t,
                            k,
                            &mut checks.arms,
                        );
                        let body = match found {
                            Some(b) => Some(Rc::new(b)),
                            None => None,
                        };
                        recipes.insert(child.address(), body);
                    }
                }
            }
            proof_decl! { if query is Layout {assert(catalog(p,t,&recipes,i+1));} }
            let Some((source, edge)) = f.relation() else {
                continue;
            };
            proof_decl! {has_source(p,i as int); assert(active(p,source)); assert(ids(m,source).len()>0);}
            let at = lookup(&self.positions, source.bucket())[0];
            let fresh = match query {
                Query::Changed(k) => i >= k,
                Query::Layout => false,
                Query::Escape(returns) => source.exposed(returns),
            };
            if fresh {
                graph.constrain(at, false);
            }
            let Some(target) = edge else {
                continue;
            };
            proof_decl! {
                assert(active(p,target)==(ids(m,target).len()>0));
            }
            let Some(&next) = lookup(&self.positions, target.bucket()).first() else {
                continue;
            };
            if !matches!(query, Query::Layout) {
                graph.require(next, at);
            }
            if matches!(query, Query::Escape(_)) {
                if let (Node::Object(Object::Local(receiver)), Node::Slot(value)) = (source, target)
                {
                    graph.constrain(next, receiver.0.0 == value.0.0);
                }
                continue;
            }
            graph.require(at, next);
            if let (Query::Layout, Node::Object(o), Fact::Publish(_, Datum::Value(v))) =
                (query, target, f)
            {
                if let Some(layout) = t.kind(v.ty).aggregate() {
                    let permit =
                        self.entries
                            .compatible(&self.positions, o, t, layout, &mut checks);
                    graph.constrain(next, permit);
                }
            }
        }
        checks.recipes = Rc::new(recipes);
        proof_decl! { let ghost rules=graph; }
        let (kept, changed) = graph.greatest();
        checks.kept = kept;
        proof_decl! {
            assert forall |b:Seq<bool>| #[trigger] allowed(p,t,m,b,p.len() as int,query)
                implies crate::dependencies::subset(b,checks.kept@) by { assert(rules.admits(b)); }
        }
        (checks, changed)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),ensures
        final(self).valid(t),old(self)@==final(self)@,out.valid(*final(self),t),
        forall |c:Checks| #[trigger] c.current(*old(self),t) ==> c.current(*final(self),t),
        final(self).reads().len()==old(self).reads().len()+2*old(self)@.len()))]
    pub(super) fn lifetimes(&mut self, t: &TypeTable) -> Lifetimes {
        Lifetimes {
            confined: self.check(t, Query::Escape(true)).0.kept,
            deferred: self.check(t, Query::Escape(false)).0.kept,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(_t),checks.valid(*self,_t),
        ensures out==lifetime(self@,o,_t)))]
    pub(super) fn lifetime(&self, o: Object, checks: &Lifetimes, _t: &TypeTable) -> (bool, bool) {
        proof_decl! {
            let ghost x=Node::Object(o);
            reflects(self@,_t,self.positions@,checks.confined@,Query::Escape(true),x);
            reflects(self@,_t,self.positions@,checks.deferred@,Query::Escape(false),x);
        }
        let xs = lookup(&self.positions, o.writers());
        match xs.first() {
            Some(&i) => (checks.confined[i], checks.deferred[i]),
            None => (false, false),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(_types),
        ensures final(self).valid(_types),old(self)@==final(self)@,
            forall |c:Checks| #[trigger] c.current(*old(self),_types) ==> c.current(*final(self),_types),
            forall |c:Lifetimes| #[trigger] c.valid(*old(self),_types) ==> c.valid(*final(self),_types),
            out==evidence(published(old(self)@,slot)),
            final(self).reads().len()==old(self).reads().len()+if published(old(self)@,slot).len()==1 {1int} else {0int}))]
    pub(super) fn elements(&mut self, slot: Slot, _types: &TypeTable) -> Evidence {
        let v = postings(&self.positions, Node::Slot(slot));
        proof_decl! {
            assert(v@.map_values(|i:usize|old(self)@[i as int])==published(self@,slot));
        }
        match v.len() {
            0 => Evidence::Pending,
            1 => match self.entries.read(v[0]) {
                Fact::Publish(_, Datum::Value(x)) => Evidence::One(x),
                _ => Evidence::Mixed,
            },
            _ => Evidence::Mixed,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(one=>requires old(self).valid(t),
        ensures final(self).valid(t),old(self)@==final(self)@,one==evidence(published(old(self)@,slot)),
            forall |u:&TypeTable| #[trigger] old(self).valid(u) ==> final(self).valid(u),
            final(out)@.to_set()==alternatives(old(self)@,slot,t),
            final(self).reads()==old(self).reads()+published(old(self)@,slot)
    ))]
    pub(super) fn collect(&mut self, slot: Slot, t: &TypeTable, out: &mut Vec<Ty>) -> Evidence {
        self.entries.gather(&self.positions, slot, t, out).0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),old(checks).current(*old(self),t),
        shared(old(handles),old(self)@,t,layouts(*old(render))),forall |s|(*old(render)).requires((s,)),
        ensures final(self).valid(t),old(self)@==final(self)@,final(checks).current(*final(self),t),
            forall |c:Lifetimes| #[trigger] c.valid(*old(self),t) ==> c.valid(*final(self),t),
            *final(render)==*old(render),shared(&*final(handles),old(self)@,t,layouts(*old(render))),
            match out {
                Ok((e,plan,kept))=>e==evidence(published(old(self)@,slot)) && chooses(old(self)@,slot,t,need,layouts(*old(render)),plan,kept),
                Err(e)=>exists |x| (*old(render)).ensures((x,),Err(e)),
            }
    ))]
    pub(super) fn select<E, F: FnMut(Carrier<Storage>) -> Result<TypeHandle, E>>(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        need: Need,
        checks: &mut Checks,
        handles: &mut Handles,
        render: &mut F,
    ) -> Result<(Evidence, RegisterPlan, bool), E> {
        let value = self
            .entries
            .gather(&self.positions, slot, t, &mut checks.arms)
            .0;
        let mut d = t.decide(&checks.arms, need);
        proof_decl! {
            let ghost base=d;
            let ghost arms=checks.arms@;
            assert(t.decided(arms,need,d));
            let ghost p=self@;
            let ghost lay=layouts(*render);
            reflects(p,t,self.positions@,checks.kept@,Query::Layout,Node::Slot(slot));
        }
        let mut memo = None;
        let object = match value {
            Evidence::One(v) => match v.identity() {
                Some(Object::Local(id)) => Some((id, v.ty)),
                _ => None,
            },
            _ => None,
        };
        let reachable = if object.is_some()
            || matches!(
                d.storage.present,
                Storage::Fixed(_) | Storage::Composite(_, _)
            ) {
            let xs = lookup(&self.positions, (slot.0, 0));
            xs.is_empty() || checks.kept[xs[0]]
        } else {
            true
        };
        if let Some((id, ty)) = object {
            match handles.get(&id.0) {
                Some(v) if reachable && d.storage.absent.is_none() && v.ty == ty => {
                    let site = Site::at(v.handle, d.access);
                    let plan = RegisterPlan {
                        site,
                        addressing: v.addressing.share(),
                    };
                    proof_decl! {
                        assert(v.approved(p,t,lay,id));
                        let ghost s=choose |s:Storage| #[trigger] v.represents(p,t,lay,id,s);
                        unique(t,t.form(v.ty),writes(p,Object::Local(id)),s);
                        let ghost c=Decision{access:d.access,storage:Carrier{present:s,absent:None}};
                        assert(proposal(p,slot,t,d,c));
                        assert(safe(p,slot,t,c.storage.present));
                        assert(selection(p,slot,t,need,c,true));
                        assert(chooses(p,slot,t,need,lay,plan,true));
                    }
                    return Ok((value, plan, true));
                }
                _ => {}
            }
            let root = Child { origin: id, ty };
            proof_decl! {
                let ghost xs=published(p,slot);
                assert(xs.len()==1);
                p.lemma_filter_contains_rev(|a:Fact|owner(a)==Some(Node::Slot(slot)),xs[0]);
                assert(p.contains(xs[0]));
                assert(listed(p,t,&checks.recipes,root)) by {assert(p[p.index_of(xs[0])]==xs[0]);}
            }
            if let Some(Some(body)) = checks.recipes.get(&root.address()) {
                let links = Projection {
                    root,
                    recipes: checks.recipes.clone(),
                };
                d.storage.present = Storage::Composite(body.clone(), Some(links));
                proof_decl! {
                    unique(t,t.form(ty),writes(p,Object::Local(id)),d.storage.present);
                    assert(linked(p,t,d.storage.present,root));
                }
                if d.storage.absent.is_none() {
                    memo = object;
                }
            }
        }
        proof_decl! {assert(proposal(p,slot,t,base,d)); }
        let kept = match d.storage.present {
            Storage::Fixed(shape) => reachable && self.supports(slot, t, shape, checks),
            Storage::Composite(_, _) => reachable,
            _ => true,
        };
        proof_decl! { assert(kept==retains(p,slot,t,d.storage.present)); }
        if !kept {
            d = t.generalize(need, d);
        }
        proof_decl! {
            assert(precise(p,slot,t,d.storage.present));
            assert(safe(p,slot,t,d.storage.present));
            assert(selection(p,slot,t,need,d,kept));
        }
        let addressing = Addressing::for_storage(t, &d.storage, &mut checks.fields);
        let handle = render(d.storage)?;
        if let (true, Some((id, ty))) = (kept, memo) {
            let v = Resolved {
                ty,
                handle,
                addressing: addressing.share(),
            };
            proof_decl! {assert(v.represents(p,t,lay,id,d.storage.present));assert(v.approved(p,t,lay,id));}
            handles.insert(id.0, v);
        }
        let site = Site::at(handle, d.access);
        let plan = RegisterPlan { site, addressing };
        proof_decl! { assert(chooses(p,slot,t,need,lay,plan,kept)); }
        Ok((value, plan, kept))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(t),old(checks).current(*old(self),t),
        ensures final(self).positions==old(self).positions,final(self).valid(t),final(checks).current(*final(self),t),old(self)@==final(self)@,out==safe(old(self)@,slot,t,Storage::Fixed(layout))))]
    fn supports(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        layout: Aggregate,
        checks: &mut Checks,
    ) -> bool {
        let v = postings(&self.positions, Node::Slot(slot));
        proof_decl! {
            let ghost row=published(self@,slot);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self@==old(self)@,self.positions==old(self).positions,checks.current(*self,t),
            forall |i:int| 0<=i<j ==> valid_origin(old(self)@,#[trigger] row[i],t,layout)
        ))]
        for j in 0..v.len() {
            proof_decl! {assert(row[j as int]==self@[v@[j as int] as int]);}
            let at = v[j];
            if let Fact::Publish(_, Datum::Value(v)) = self.entries.read(at) {
                let Some(o) = v.identity() else { continue };
                if !self
                    .entries
                    .compatible(&self.positions, o, t, layout, checks)
                {
                    return false;
                }
            }
        }
        true
    }
    #[cfg(test)]
    pub(super) fn column(&self, i: Slot, side: u64) -> impl Iterator<Item = Fact> + '_ {
        lookup(&self.positions, (i.0, side))
            .iter()
            .map(|&j| self.entries.at(j))
    }
    #[cfg(test)]
    pub(super) fn accesses(&self) -> impl Iterator<Item = Access> + '_ {
        self.entries.iter().filter_map(|f| match f {
            Fact::Site(a) => Some(a),
            _ => None,
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Log<Fact> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires hash_map_inv(m),indexed(old(self)@.items,m@,t),
        ensures old(self)@.items==final(self)@.items,
            out.is_some()==complete(t,k,writes(old(self)@.items,o)),
            out matches Some(b) ==> projected(t,k,writes(old(self)@.items,o),Storage::Composite(Rc::new(b),None)) &&
                recoverable(t,k,writes(old(self)@.items,o),Storage::Composite(Rc::new(b),None))
    ))]
    fn project(
        &mut self,
        m: &Positions,
        o: Object,
        t: &TypeTable,
        k: TyKind,
        values: &mut Vec<Ty>,
    ) -> Option<Body> {
        let mut initial = match k {
            TyKind::RecordLiteral(r) => Initial::Record(t.initial_columns(r)),
            TyKind::ListLiteral => Initial::List(Cell::new()),
            _ => return None,
        };
        let v = postings(m, Node::Object(o));
        proof_decl! {
            let ghost p=self@.items;
            let ghost xs=writes(p,o);
            assert(v@.map_values(|i:usize|p[i as int])==writers(p,o));
            assert forall |n| #[trigger] terms(t,xs.take(0),n)==empty() by {
                assert(terms(t,xs.take(0),n).0 =~= Set::empty()); assert(terms(t,xs.take(0),n).1 =~= empty().1);
            }
            let ghost init=initial; if let Initial::List(items)=init {
                assert(items@ == empty());
            } else if let Initial::Record(r)=init {
                assert(k matches TyKind::RecordLiteral(id) && r.initial(t.data.props(id)));
                assert forall |n| #[trigger] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(t,xs.take(0),Some(n)) by {}
            }
            assert(initial.accumulated(t,k,xs.take(0)));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self@.items==p,initial.accumulated(t,k,xs.take(j as int))
        ))]
        for j in 0..v.len() {
            proof_decl! {
                assert(writers(p,o)[j as int]==p[v@[j as int] as int]);
                p.lemma_filter_pred(|f:Fact|owner(f)==Some(Node::Object(o)),j as int);
                let ghost entry=xs[j as int];
                let ghost prefix=xs.take(j as int);
                let ghost prior=initial;
            }
            let Fact::Site(w) = self.read(v[j]) else {
                unreachable!()
            };
            let Port::Write(source) = w.port else {
                unreachable!()
            };
            let (evidence, present) = self.gather(m, source, t, values);
            let child = match evidence {
                Evidence::One(Value {
                    ty,
                    origin: Provenance::Object(origin),
                }) => Some(Child { ty, origin }),
                _ => None,
            };
            proof_decl! {
                assert(entry==(w.property,published(p,source)));
                values@.lemma_cardinality_of_empty_set_is_0();
            }
            if !present || values.is_empty() {
                return None;
            }
            match w.property {
                Selector::Member(Part::Data, Property::Field(key)) => {
                    let Initial::Record(fields) = &mut initial else {
                        return None;
                    };
                    if !fields.write(key, values, child) {
                        return None;
                    }
                    proof_decl! {assert(writes_cell(entry,Some(key)));}
                }
                Selector::Member(Part::Data, Property::Item(_) | Property::Element) => {
                    let Initial::List(items) = &mut initial else {
                        return None;
                    };
                    items.include(values, child);
                    proof_decl! {
                        broadcast use Seq::<_>::lemma_push_map_commute;
                        assert(writes_cell(entry,None));
                        append_write(t,prefix,entry,None,child);
                    }
                }
                _ => return None,
            }
            proof_decl! {
                broadcast use Seq::<_>::lemma_push_map_commute;
                assert(plain(t,k,entry));
                crate::law::extend(prefix,entry,|a:Write|plain(t,k,a));
                assert(xs.take(j+1) =~= prefix.push(entry));
                let ghost init=initial;
                if let Initial::Record(r)=init {
                    assert forall |n| #[trigger] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(t,xs.take(j+1),Some(n)) by {
                        append_write(t,prefix,entry,Some(n),child);
                        if let Initial::Record(old_r)=prior {assert(r.has(n)==old_r.has(n));}
                    }
                }
                assert(initial.accumulated(t,k,xs.take(j+1)));
            }
        }
        proof_decl! { assert(initial.accumulated(t,k,xs)); }
        let body = match initial {
            Initial::List(items) => Some(Body::List(items)),
            Initial::Record(fields) => {
                proof_decl! {
                    assert((|n|fields.has(n)) =~= (|n|initializes(t,k,Some(n))));
                    assert forall |n| #[trigger] initializes(t,k,Some(n))==fields.has(n) && fields.values(n)==terms(t,xs,Some(n)) by {}
                    assert((|n|fields.values(n)) =~= (|n|terms(t,xs,Some(n)))) by {
                        assert forall |n| #[trigger] fields.values(n)==terms(t,xs,Some(n)) by { assert(fields.has(n)==initializes(t,k,Some(n))); }
                    }
                }
                Some(Body::Values(Vec::new(), fields.finish()?))
            }
        };
        proof_decl! {
            let ghost result=body; if let Some(b)=result {unique(t,k,xs,Storage::Composite(Rc::new(b),None));}
        }
        body
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires hash_map_inv(m),indexed(old(self)@.items,m@,t),old(checks).exact(old(self)@.items,t),
        ensures old(self)@.items==final(self)@.items,
            final(checks).exact(final(self)@.items,t),old(checks).kept==final(checks).kept,old(checks).recipes==final(checks).recipes,ok==permits(old(self)@.items,o,t,layout)))]
    fn compatible(
        &mut self,
        m: &Positions,
        o: Object,
        t: &TypeTable,
        layout: Aggregate,
        checks: &mut Checks,
    ) -> bool {
        let lane = o.writers();
        if let Some((saved, ok)) = checks.known.get(&lane) {
            if *saved == layout {
                return *ok;
            }
        }
        let ok = self.permits_layout(m, o, t, layout, &mut checks.arms);
        checks.known.insert(lane, (layout, ok));
        ok
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(one=>requires hash_map_inv(m),indexed(old(self)@.items,m@,t),
        ensures old(self)@.items==final(self)@.items,one.0==evidence(published(old(self)@.items,slot)),one.1==data(old(self)@.items,slot),
            final(out)@.to_set()==alternatives(old(self)@.items,slot,t),
            final(self)@.reads==old(self)@.reads+published(old(self)@.items,slot)
    ))]
    fn gather(
        &mut self,
        m: &Positions,
        slot: Slot,
        t: &TypeTable,
        out: &mut Vec<Ty>,
    ) -> (Evidence, bool) {
        let v = postings(m, Node::Slot(slot));
        proof_decl! {
            let ghost xs=published(self@.items,slot);
            assert(v@.map_values(|i:usize|old(self)@.items[i as int])==xs);
            let ghost ids=xs.map_values(|f:Fact|arm(f));
        }
        out.clear();
        let mut one = Evidence::Pending;
        let mut present = true;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            one==evidence(xs.take(j as int)),
            present==all_data(xs.take(j as int)),
            self@.items==old(self)@.items,ordered(out@),out@.to_set()==t.data.flatten(ids.take(j as int)),
            self@.reads==old(self)@.reads+xs.take(j as int)
        ))]
        for j in 0..v.len() {
            let item = self.read(v[j]);
            one = match item {
                Fact::Publish(_, Datum::Value(x)) => {
                    present &= !matches!(x.origin, Provenance::Missing);
                    extend_types(out, t.alternatives(&x.ty));
                    if j == 0 {
                        Evidence::One(x)
                    } else {
                        Evidence::Mixed
                    }
                }
                _ => {
                    present = false;
                    Evidence::Mixed
                }
            };
            proof_decl! {
                assert(item==xs[j as int]);
                assert(xs.take(j+1) =~= xs.take(j as int).push(item));
                crate::law::extend(xs.take(j as int),item,|a:Fact| a matches Fact::Publish(_,Datum::Value(v)) && v.origin !is Missing);
            }
        }
        (one, present)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires shape matches Aggregate::Record(p) ==> old(names).ready(t.data.props(p)),
         ensures shape matches Aggregate::Record(p) ==> final(names).ready(t.data.props(p)),
            out==fits(t,shape,selector,values@.to_set())))]
    fn admits(
        names: &mut Fields,
        pos: usize,
        selector: Selector,
        t: &TypeTable,
        shape: Aggregate,
        values: &[Ty],
    ) -> bool {
        match (shape, selector) {
            (
                Aggregate::Array(e),
                Selector::Member(Part::Data, Property::Item(_) | Property::Element),
            ) => t.covers(e, values),
            (Aggregate::Tuple(r), Selector::Member(Part::Data, Property::Item(j))) => {
                let fields = t.ty_slice(r);
                (j as usize) < fields.len() && t.covers(fields[j as usize], values)
            }
            (Aggregate::Record(p), Selector::Member(Part::Data, Property::Field(key))) => t
                .find_field(names, p, pos, key, Filter::Writes(values))
                .is_some(),
            _ => false,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires hash_map_inv(m),indexed(old(self)@.items,m@,t),
        ensures old(self)@.items==final(self)@.items,out==permits(old(self)@.items,o,t,shape)))]
    fn permits_layout(
        &mut self,
        m: &Positions,
        o: Object,
        t: &TypeTable,
        shape: Aggregate,
        values: &mut Vec<Ty>,
    ) -> bool {
        let v = postings(m, Node::Object(o));
        let mut names = Fields::new();
        proof_decl! {
            let ghost p=self@.items;
            let ghost xs=writes(p,o);
            assert(v@.map_values(|i:usize|p[i as int])==writers(p,o));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self@.items==p,
            shape matches Aggregate::Record(id) ==> names.ready(t.data.props(id)),
            forall |i:int| 0<=i<j ==> fits(t,shape,(#[trigger] xs[i]).0,crate::index::values(t,xs[i].1))
        ))]
        for j in 0..v.len() {
            proof_decl! {
                assert(writers(p,o)[j as int]==p[v@[j as int] as int]);
                p.lemma_filter_pred(|f:Fact|owner(f)==Some(Node::Object(o)),j as int);
            }
            let Fact::Site(w) = self.read(v[j]) else {
                unreachable!()
            };
            let Port::Write(source) = w.port else {
                unreachable!()
            };
            self.gather(m, source, t, values);
            proof_decl! { assert(xs[j as int]==(w.property,published(p,source))); }
            if !Self::admits(&mut names, j, w.property, t, shape, values) {
                return false;
            }
        }
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    final(q).size()==old(q).size()+fires(t,a,b) as int, a==b ==> final(q).size()==old(q).size()+unary(a),
    adds(t,a,b,old(q)@,final(q)@)))]
fn emit(q: &mut Agenda, a: Fact, b: Fact, t: &TypeTable) {
    proof_decl! {
        if let Fact::Declare(i,p,k)=a {
            assert(interaction(t,a,a,crate::fact::projection(i,p,k)));
        }
    }
    if let Some(f) = a.interact(b, t) {
        proof_decl! { assert(interaction(t,a,b,f)); }
        q.push(f);
    }
}
