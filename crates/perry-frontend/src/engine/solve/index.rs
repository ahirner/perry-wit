use super::dependencies::Dependencies;
use super::fact::Datum;
use super::postings::Offsets;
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
use crate::engine::types::Site;
use crate::engine::types::{
    Aggregate, Body, Columns, Need, Storage, Ty, TyKind, TypeTable, extend_types,
};
use perry_mir::{Carrier, worklist::Worklist};
use pliron::r#type::TypeHandle;

#[derive(Clone, Copy)]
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
    List(Vec<Ty>),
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
    forall |p:Row,t:&TypeTable| #[trigger] indexed(p,m@,t) ==> sorted(p,v@) && v@.map_values(|i:usize|p[i as int])==published(p,slot)))]
fn publications(m: &Positions, slot: Slot) -> &[usize] {
    proof_decl! {
        reveal(indexed);
        assert forall |p:Row,t:&TypeTable| #[trigger] indexed(p,m@,t) implies {
            let v=offsets(m@,(slot.0,0));
            sorted(p,v) && v.map_values(|i:usize|p[i as int])==published(p,slot)
        } by {
            assert((|a:Fact|a.posts(t,(slot.0,0))) =~= (|a:Fact|a matches Fact::Publish(r,_) && r==slot));
        }
    }
    lookup(m, (slot.0, 0))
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
          forall |o:crate::relation::OriginId| o.0.0<frames ==>
            #[trigger] final(ready)@.contains(Reader::Body(InstanceId(o.0.0))) ||
            lifetime(old(self)@.take(start as int),Object::Local(o),t)==lifetime(old(self)@,Object::Local(o),t),
          forall |i:Slot| i.0.0<frames && i.0.1!=u32::MAX ==>
             #[trigger] final(ready)@.contains(Reader::Body(InstanceId(i.0.0))) ||
             (forall |s:Storage| #[trigger] retains(old(self)@.take(start as int),i,t,s)==retains(old(self)@,i,t,s))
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
                implies (forall |s:Storage| #[trigger] retains(p.take(start as int),i,t,s)==retains(p,i,t,s)) by {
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
        let mut checks = Checks {
            arms: Vec::new(),
            known: HashMap::default(),
            kept: Vec::new(),
        };
        proof_decl! {
            let ghost p=self@;
            let ghost m=self.positions@;
            partition(p,m,t);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self@==p,self.positions@==m,self.valid(t),checks.exact(p,t),
            !(query is Layout) ==> self.probes()==old(self).probes(),!(query is Layout) ==> self.reads().len()==old(self).reads().len()+i,
            graph.valid(),graph.size()==n,graph.links()<=if query is Changed {2*i} else {i as int},
            forall |b:Seq<bool>| #[trigger] graph.admits(b) <==> allowed(p,t,m,b,i as int,query)
        ))]
        for i in 0..n {
            let f = self.entries.read(i);
            let Some((source, edge)) = f.relation() else {
                continue;
            };
            proof_decl! {assert(p.contains(f)); assert(active(p,source)); assert(ids(m,source).len()>0);}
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
            trace(self@,_t,Query::Escape(true),x);
            reflects(self@,_t,self.positions@,checks.deferred@,Query::Escape(false),x);
            trace(self@,_t,Query::Escape(false),x);
        }
        let xs = lookup(&self.positions, o.writers());
        match xs.first() {
            Some(&i) => (checks.confined[i], checks.deferred[i]),
            None => (false, false),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),old(checks).current(*old(self),t),
        ensures final(self).valid(t),old(self)@==final(self)@,final(checks).current(*final(self),t),
            forall |c:Lifetimes| #[trigger] c.valid(*old(self),t) ==> c.valid(*final(self),t),out==evidence(published(old(self)@,slot))))]
    pub(super) fn elements(&mut self, slot: Slot, t: &TypeTable, checks: &mut Checks) -> Evidence {
        self.entries
            .gather(&self.positions, slot, t, &mut checks.arms)
            .0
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
            trace(p,t,Query::Layout,Node::Slot(slot));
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
            || matches!(d.storage.present, Storage::Fixed(_) | Storage::Composite(_))
        {
            proof_decl! {reflects(p,t,self.positions@,checks.kept@,Query::Layout,Node::Slot(slot));}
            let xs = lookup(&self.positions, (slot.0, 0));
            xs.is_empty() || checks.kept[xs[0]]
        } else {
            true
        };
        if let Some((id, ty)) = object {
            match handles.get(&id.0) {
                Some(&v) if reachable && d.storage.absent.is_none() && v.ty == ty => {
                    let site = Site::at(v.handle, d.access);
                    let plan = RegisterPlan {
                        site,
                        addressing: v.addressing,
                    };
                    proof_decl! {
                        assert(v.approved(p,t,lay,id));
                        let ghost s=choose |s:Storage| #[trigger] v.represents(p,t,lay,id,s);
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
            if let Some(body) = self.entries.project(
                &self.positions,
                Object::Local(id),
                t,
                t.kind(ty),
                &mut checks.arms,
            ) {
                d.storage.present = Storage::Composite(Box::new(body));
                if d.storage.absent.is_none() {
                    memo = object;
                }
            }
        }
        proof_decl! {assert(proposal(p,slot,t,base,d)); }
        let kept = match d.storage.present {
            Storage::Fixed(shape) => reachable && self.supports(slot, t, shape, checks),
            Storage::Composite(_) => reachable,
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
        let addressing = Addressing::for_storage(&d.storage);
        let handle = render(d.storage)?;
        if let (true, Some((id, ty))) = (kept, memo) {
            let v = Resolved {
                ty,
                handle,
                addressing,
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
        let v = publications(&self.positions, slot);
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
            out.is_some()==complete(old(self)@.items,t,k,writers(old(self)@.items,o)),
            out matches Some(b) ==> projected(old(self)@.items,t,k,writers(old(self)@.items,o),Storage::Composite(Box::new(b)))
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
            TyKind::ListLiteral => Initial::List(Vec::new()),
            _ => return None,
        };
        let v = lookup(m, o.writers());
        proof_decl! {
            reveal(indexed);
            let ghost p=self@.items;
            let ghost xs=writers(p,o);
            assert(index(t,p,o.writers(),v@));
            assert((|a:Fact|a.posts(t,o.writers())) =~= (|a:Fact| a matches Fact::Site(w) && w.port is Write && w.object==o));
            assert(v@.map_values(|i:usize|p[i as int])==xs);
            assert forall |n| #[trigger] terms(p,t,xs.take(0),n)==ISet::empty() by {
                assert(terms(p,t,xs.take(0),n) =~= ISet::empty());
            }
            let ghost init=initial; if let Initial::List(items)=init {
                assert(items@.to_set().to_iset() =~= ISet::empty());
            } else if let Initial::Record(r)=init {
                assert(k matches TyKind::RecordLiteral(id) && r.initial(t.data.props(id)));
                assert forall |n| #[trigger] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(p,t,xs.take(0),Some(n)) by {}
            }
            assert(initial.accumulated(p,t,k,xs.take(0)));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self@.items==p,initial.accumulated(p,t,k,xs.take(j as int))
        ))]
        for j in 0..v.len() {
            proof_decl! {
                assert(v@.contains(v@[j as int]));
                assert(p[v@[j as int] as int]==xs[j as int]);
                let ghost prefix=xs.take(j as int);
                let ghost prior=initial;
            }
            let Fact::Site(w) = self.read(v[j]) else {
                unreachable!()
            };
            let Port::Write(source) = w.port else {
                unreachable!()
            };
            let (_, present) = self.gather(m, source, t, values);
            proof_decl! {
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
                    if !fields.write(key, values) {
                        return None;
                    }
                    proof_decl! {
                        assert(writes_cell(Fact::Site(w),Some(key)));
                        append_terms(p,t,prefix,w,Some(key));
                    }
                }
                Selector::Member(Part::Data, Property::Item(_) | Property::Element) => {
                    let Initial::List(items) = &mut initial else {
                        return None;
                    };
                    extend_types(items, values);
                    proof_decl! {
                        assert(writes_cell(Fact::Site(w),None));
                        append_terms(p,t,prefix,w,None);
                        assert(items@.to_set().to_iset() =~= terms(p,t,prefix.push(Fact::Site(w)),None));
                    }
                }
                _ => return None,
            }
            proof_decl! {
                assert(plain(p,t,k,Fact::Site(w)));
                crate::law::extend(prefix,Fact::Site(w),|a:Fact|plain(p,t,k,a));
                assert(xs.take(j+1) =~= prefix.push(Fact::Site(w)));
                let ghost init=initial;
                if let Initial::Record(r)=init {
                    assert forall |n| #[trigger] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(p,t,xs.take(j+1),Some(n)) by {
                        if let Initial::Record(old_r)=prior {assert(r.has(n)==old_r.has(n));}
                    }
                }
                assert(initial.accumulated(p,t,k,xs.take(j+1)));
            }
        }
        proof_decl! { assert(initial.accumulated(p,t,k,xs)); }
        match initial {
            Initial::List(items) => Some(Body::List(items)),
            Initial::Record(fields) => {
                proof_decl! {
                    assert forall |n| #[trigger] initializes(t,k,Some(n)) implies assigned(xs,n)==(fields.values(n)!=ISet::<Ty>::empty()) by {
                        assert(fields.has(n));
                        inhabited(p,t,k,xs,n);
                    }
                    assert((|n|fields.has(n)) =~= (|n|initializes(t,k,Some(n))));
                    assert((|n|fields.values(n)) =~= (|n|terms(p,t,xs,Some(n)))) by {
                        assert forall |n| #[trigger] fields.values(n)==terms(p,t,xs,Some(n)) by { assert(fields.has(n)==initializes(t,k,Some(n))); }
                    }
                }
                let row = fields.finish();
                proof_decl! {
                    if complete(p,t,k,xs) {
                        assert forall |n| #[trigger] fields.has(n) implies fields.values(n)!=ISet::<Ty>::empty() by {
                            assert(initializes(t,k,Some(n)));
                        }
                    }
                    if row.is_some() {
                        assert forall |n| #[trigger] initializes(t,k,Some(n)) implies assigned(xs,n) by {
                            assert(fields.has(n));
                        }
                    }
                    assert(row.is_some()==complete(p,t,k,xs));
                }
                Some(Body::Values(Vec::new(), row?))
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires hash_map_inv(m),indexed(old(self)@.items,m@,t),old(checks).exact(old(self)@.items,t),
        ensures old(self)@.items==final(self)@.items,
            final(checks).exact(final(self)@.items,t),old(checks).kept==final(checks).kept,ok==permits(old(self)@.items,o,t,layout)))]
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
        let v = publications(m, slot);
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==fits(t,shape,selector,values@.to_set())))]
    fn admits(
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
            (Aggregate::Record(p), Selector::Member(Part::Data, Property::Field(key))) => {
                let fields = t.object_slice(p);
                if let Some(f) = fields.get(pos) {
                    if f.name == key && t.covers(f.ty, values) {
                        return true;
                    }
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant
                    forall |j:int| 0<=j<k && (#[trigger] fields@[j]).name==key ==> !t.accepts(fields@[j].ty,values@)
                ))]
                for k in 0..fields.len() {
                    let f = fields[k];
                    if f.name == key && t.covers(f.ty, values) {
                        return true;
                    }
                }
                false
            }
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
        let v = lookup(m, o.writers());
        proof_decl! {
            reveal(indexed); reveal(covers_write);
            let ghost p=self@.items;
            assert(index(t,p,o.writers(),v@));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self@.items==p,
            forall |i:int| 0<=i<j ==> (p[#[trigger] v@[i] as int] matches Fact::Site(w) && covers_write(p,t,shape,w))
        ))]
        for j in 0..v.len() {
            proof_decl! { assert(v@.contains(v@[j as int])); }
            let Fact::Site(w) = self.read(v[j]) else {
                unreachable!()
            };
            let Port::Write(source) = w.port else {
                unreachable!()
            };
            self.gather(m, source, t, values);
            if !Self::admits(j, w.property, t, shape, values) {
                return false;
            }
        }
        proof_decl! {
            assert forall |w:Access| #[trigger] p.contains(Fact::Site(w)) && w.port is Write && w.object==o
                implies covers_write(p,t,shape,w) by {
                let i=p.index_of(Fact::Site(w)) as usize;
                assert(v@.contains(i));
                let k=v@.index_of(i);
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
