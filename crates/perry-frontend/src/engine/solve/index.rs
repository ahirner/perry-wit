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
use super::{InstanceId, bindings::Binding};
use crate::engine::construction::Interner;
use crate::engine::postings::Offsets;
use crate::engine::relation::OriginId;
use crate::engine::types::{
    Aggregate, Body, Cell, Checked, Child, Columns, Fields, Filter, Need, Projection, Recipes,
    Site, Storage, Ty, TyKind, TypeTable, extend_types,
};
#[cfg(verus_keep_ghost)]
use perry_mir::Carrier;
use perry_mir::capture::{Capture, Mode};
use std::rc::Rc;

type Identity = (u32, u32);
#[derive(Clone, Copy)]
#[repr(u8)]
enum Topic {
    All,
    Computed,
    Text,
    Symbol,
    Item,
    Capture,
}
type SelectorKey = (Topic, u32);
const ALL: SelectorKey = (Topic::All, 0);

#[derive(Clone, Copy)]
#[repr(u8)]
enum Role {
    Provider,
    Consumer,
    Declaration,
}

pub(super) type Bucket = (Identity, (u8, u8, u8), u32);
pub(super) struct Lifetimes {
    confined: Vec<bool>,
    deferred: Vec<bool>,
}

pub(super) struct Checks {
    arms: Vec<Ty>,
    kept: Vec<bool>,
    fields: super::root::Directories,
    recipes: Rc<Recipes>,
}

impl Checks {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.book()))]
    pub(super) fn recipes(&self) -> &Recipes {
        &self.recipes
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Object {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec),verus_spec(returns self.address(t)))]
    fn address(self, t: Ty) -> (Identity, u64) {
        match self {
            Self::Exposed => ((0, 0), (u32::MAX as u64 + 1) + t.0 as u64),
            Self::Local(origin) => Child { origin, ty: t }.address(),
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
    Escape(bool),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Node {
    #[cfg_attr(verus_keep_ghost,verus_spec(returns visible(self,returns)))]
    fn exposed(self, returns: bool) -> bool {
        match self {
            Self::Object(o) => {
                matches!(o, Object::Exposed) || matches!(o,Object::Local(id) if id.0.1==u32::MAX)
            }
            Self::Slot(i) => {
                i.0.1 == u32::MAX && i.0.0 != u32::MAX
                    || (u32::MAX - 4 <= i.0.1 && i.0.1 <= u32::MAX - if returns { 2 } else { 3 })
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec),verus_spec(returns self.channel(role,key)))]
    fn channel(self, role: Role, key: SelectorKey) -> Bucket {
        let (id, kind) = match self {
            Self::Slot(i) => (i.0, 0),
            Self::Object(Object::Local(o)) => (o.0, 1),
            Self::Object(Object::Exposed) => ((0, 0), 2),
        };
        (id, (kind, role as u8, key.0 as u8), key.1)
    }

    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec),verus_spec(returns self.bucket()))]
    pub(super) fn bucket(self) -> Bucket {
        self.channel(Role::Provider, ALL)
    }
}

enum Initial {
    Fixed(Aggregate, Fields),
    Element(Cell),
    Record(Columns),
}

type Positions = HashMap<Bucket, Offsets>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Evidence {
    Pending,
    One(Value),
    Mixed,
}

impl Evidence {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.child()))]
    fn child(self) -> Option<Child> {
        match self {
            Self::One(Value {
                ty,
                origin: Provenance::Object(origin),
            }) => Some(Child { ty, origin }),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.callable(t,c)))]
    pub(super) fn template(
        self,
        t: &TypeTable,
        c: super::body::Callee,
    ) -> Option<super::TemplateId> {
        use super::body::Callee;
        use crate::engine::types::FuncIdentity;
        let Self::One(v) = self else { return None };
        let kind = t.kind(v.ty);
        match c {
            Callee::Direct(t) => return Some(t),
            Callee::Member {
                receiver,
                builtin,
                property,
            } => {
                use super::body::Receiver;
                let matches = match receiver {
                    Receiver::Array => matches!(
                        kind,
                        TyKind::ListLiteral
                            | TyKind::Fixed(Aggregate::Array(_) | Aggregate::Tuple(_))
                    ),
                    Receiver::Native(ty) => v.ty == ty,
                };
                return Some(if matches { builtin } else { property });
            }
            Callee::Callback => {}
        }
        match kind {
            TyKind::Func(
                FuncIdentity::Capturing(k) | FuncIdentity::Fresh(k) | FuncIdentity::Static(k),
            ) => Some(k),
            _ => None,
        }
    }
}

/// Each fact has one stable offset, even when both exact and wildcard lookups need it.
pub(super) struct Index {
    entries: Log<Fact>,
    positions: Positions,
    fields: super::root::Directories,
}

impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures match out {
        None=>owner(self).is_none(),
        Some((x,y))=>owner(self)==Some(x) && dependency(self)==y,
    }))]
    pub(super) fn relation(self) -> Option<(Node, Option<Node>)> {
        let (source, Role::Provider) = self.lane() else {
            return None;
        };
        let target = match self {
            Self::Publish(_, Datum::Value(v)) => match v.identity() {
                Some(o) => Some(Node::Object(o)),
                None => None,
            },
            Self::Site(Access {
                port: Port::Write(slot),
                ..
            }) => Some(Node::Slot(slot)),
            _ => None,
        };
        Some((source, target))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.lane()))]
    fn lane(self) -> (Node, Role) {
        match self {
            Self::Publish(i, _) => (Node::Slot(i), Role::Provider),
            Self::Consume(i, _) => (Node::Slot(i), Role::Consumer),
            Self::Declare(i, ..) => (Node::Slot(i), Role::Declaration),
            Self::Site(a) => (
                Node::Object(a.object),
                match a.port {
                    Port::Read(_) => Role::Consumer,
                    Port::Write(_) => Role::Provider,
                },
            ),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.key(t)))]
    fn selector(self, t: &TypeTable) -> SelectorKey {
        let Self::Site(a) = self else {
            return ALL;
        };
        let key = match a.property {
            Selector::Capture(id) => return (Topic::Capture, id.0),
            Selector::Member(_, key) | Selector::Has(key) | Selector::Absent(key) => key,
            _ => return (Topic::Computed, 0),
        };
        match key {
            Property::Field(id) => match perry_mir::array_index(t.bytes(id)) {
                Some(i) => (Topic::Item, i),
                None => (Topic::Text, id.index() as u32),
            },
            Property::Item(i) => (Topic::Item, i),
            Property::Symbol(id) => (Topic::Symbol, id.index() as u32),
            _ => (Topic::Computed, 0),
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
    forall |p:Row,t:&TypeTable| #[trigger] indexed(p,m@,t) ==> sorted(p,v@) && v@.map_values(|i:usize|p[i as int])==history(p,n) &&
    (p.no_duplicates() && v@.len()>0 ==> v@[0]==address(p,n))))]
fn postings(m: &Positions, n: Node) -> &[usize] {
    proof_decl! {
        broadcast use representative;
        reveal(indexed);
        assert forall |p:Row,t:&TypeTable| #[trigger] indexed(p,m@,t) implies {
            let v=offsets(m@,n.bucket());
            sorted(p,v) && v.map_values(|i:usize|p[i as int])==history(p,n) &&
            (p.no_duplicates() && v.len()>0 ==> v[0]==address(p,n))
        } by {
            assert((|a:Fact|a.posts(t,n.bucket())) =~= (|a:Fact|owner(a)==Some(n)));
            let v=offsets(m@,n.bucket());
            if v.len()>0 {assert(p[v[0] as int]==history(p,n)[0]);}
        }
    }
    lookup(m, n.bucket())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Index {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@.len()==0, forall |t:&TypeTable| #[trigger] out.valid(t)))]
    pub(super) fn empty() -> Self {
        proof_decl! {reveal(indexed);reveal(Seq::filter);}
        Self {
            entries: Log::default(),
            positions: HashMap::default(),
            fields: super::root::directories(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),ensures
        final(self).valid(t),final(self)@.len()<=usize::MAX,final(self).reads()==old(self).reads(),final(self).probes()==old(self).probes()+1,
        out.is_some()==!old(self)@.contains(a),out matches Some(k) ==> k==a.key(t),
        final(self)@==if out is Some {old(self)@.push(a)}else{old(self)@}))]
    fn register(&mut self, a: Fact, t: &TypeTable) -> Option<SelectorKey> {
        let n = self.entries.len();
        if !self.entries.insert(a) {
            return None;
        }
        let (node, role) = a.lane();
        let key = a.selector(t);
        self.positions
            .entry(node.channel(role, ALL))
            .or_insert(Offsets::empty())
            .push(n);
        if !matches!(key.0, Topic::All) {
            self.positions
                .entry(node.channel(role, key))
                .or_insert(Offsets::empty())
                .push(n);
        }
        proof_decl! {
            reveal(indexed);
            let ghost p=old(self)@;
            let ghost z=self@;
            assert forall |k:Bucket| index(t,z,k,#[trigger] offsets(self.positions@,k)) by {
                let x=offsets(old(self).positions@,k);
                let y=offsets(self.positions@,k);
                assert(index(t,p,k,x));
                assert(y==if a.posts(t,k){x.push(n)}else{x});
                let v=x.map_values(|i:usize|p[i as int]);
                assert(y.map_values(|i:usize|z[i as int]) =~= if a.posts(t,k){v.push(a)}else{v});
                assert forall |i:usize| i<z.len() implies (#[trigger] y.contains(i) <==> z[i as int].posts(t,k)) by {
                    if x.contains(i) { let j=x.index_of(i); }
                }
            }
        }
        Some(key)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires hash_map_inv(m),start==a.key(_t),ensures
        forall |p:Row| #[trigger] indexed(p.push(a),m@,_t)==>selected(p,|b:Fact|a.candidate(_t,b),out.0@,out.1@)))]
    fn partners<'a>(
        m: &'a Positions,
        a: Fact,
        start: SelectorKey,
        _t: &TypeTable,
    ) -> (&'a [usize], &'a [usize]) {
        proof_decl! {reveal(indexed);reveal(Fact::candidate);}
        let (g, side) = a.lane();
        let other = match side {
            Role::Provider => Role::Consumer,
            Role::Consumer => Role::Provider,
            Role::Declaration => return (&[], &[]),
        };
        let (x, y) = if matches!(start.0, Topic::All | Topic::Computed) {
            (lookup(m, g.channel(other, ALL)), &[] as &[usize])
        } else {
            (
                lookup(m, g.channel(other, start)),
                lookup(m, g.channel(other, (Topic::Computed, 0))),
            )
        };
        (x, y)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(fresh=>requires old(self).valid(t),
        ensures old(self).recorded(*final(self),a,fresh,*old(q),*final(q),t)))]
    pub(super) fn record(&mut self, a: Fact, q: &mut Agenda, t: &TypeTable) -> Option<usize> {
        let key = self.register(a, t)?;
        let (x, y) = Self::partners(&self.positions, a, key, t);
        proof_decl! {
            let ghost p=old(self)@;
            let ghost accept=|b:Fact|a.candidate(t,b);
            assert(p.take(0) =~=Seq::<Fact>::empty());
            reveal(Seq::filter);
            let ghost mut pos=0int;
        }
        if let Fact::Declare(i, part, key) = a {
            proof_decl! { assert(interaction(t,a,a,crate::fact::projection(i,part,key))); }
            q.push(Fact::Publish(i, Datum::Descriptor(part, key.unresolved())));
        }
        let (mut i, mut j) = (0, 0);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant crate::root::current(&self.fields,t),0<=pos<=p.len(),cursor(x@,i as int,pos),cursor(y@,j as int,pos),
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
            if let Some(f) = a.interact(b, t, &mut self.fields) {
                proof_decl! { assert(interaction(t,a,b,f)); }
                q.push(f);
            }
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
        Some(i + j)
    }

    /// Terminal storage columns have no semantic readers.
    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).valid(_t),home.0.1>=crate::engine::relation::LOCAL_LIMIT,
        ensures final(self).valid(_t),final(self)@==if old(self)@.contains(Fact::Publish(home,d)){
            old(self)@
        }else{old(self)@.push(Fact::Publish(home,d))},
        forall |i:Slot| i.0.1<crate::engine::relation::LOCAL_LIMIT ==> #[trigger] published(final(self)@,i)==published(old(self)@,i)))]
    pub(super) fn project(&mut self, home: Slot, d: Datum, _t: &TypeTable) {
        let fact = Fact::Publish(home, d);
        if self.register(fact, _t).is_some() {
            proof_decl! {
                assert forall |i:Slot| i.0.1<crate::engine::relation::LOCAL_LIMIT implies #[trigger] published(self@,i)==published(old(self)@,i)
                    by {unrelated(old(self)@,fact,Node::Slot(i));}
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),
        ensures old(self).same(*final(self)),
           !(query is Layout) ==> final(self).reads().len()==old(self).reads().len()+old(self)@.len(),
           match query {
              Query::Layout=>out.current(*final(self),t) && hash_map_inv(out.book()),
              Query::Escape(_)=>out.solves(*old(self),t,query)
           }
    ))]
    pub(super) fn check(&mut self, t: &TypeTable, query: Query) -> Checks {
        let n = self.entries.len();
        let mut graph = Dependencies::new(n);
        let mut recipes = Recipes::default();
        let mut arms = Vec::new();
        proof_decl! {
            let ghost p=self@;
            let ghost m=self.positions@;
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self@==p,self.positions@==m,self.valid(t),self.probes()==old(self).probes(),
            query is Layout ==> catalog(p,t,&recipes,i as int),
            !(query is Layout) ==> self.reads().len()==old(self).reads().len()+i,
            graph.valid(),graph.size()==n,graph.links()<=i,
            forall |b:Seq<bool>| #[trigger] graph.admits(b) <==> allowed(p,t,b,i as int,query)
        ))]
        for i in 0..n {
            let f = self.entries.read(i);
            let mut permit = true;
            if let (Query::Layout, Fact::Publish(_, Datum::Value(v))) = (query, f) {
                if let Some(o) = v.identity() {
                    let k = t.kind(v.ty);
                    if matches!(
                        k,
                        TyKind::ListLiteral | TyKind::PromiseView | TyKind::RecordLiteral(_)
                    ) || matches!(k, TyKind::Fixed(_))
                    {
                        let address = o.address(v.ty);
                        if !recipes.contains_key(&address) {
                            let found = self.entries.project(&self.positions, o, t, k, &mut arms);
                            recipes.insert(address, found);
                        }
                        if matches!(k, TyKind::Fixed(_)) {
                            permit = matches!(recipes.get(&address), Some(Some(Checked::Fixed)));
                        }
                    }
                }
            }
            proof_decl! { if query is Layout {assert(catalog(p,t,&recipes,i+1));} }
            let Some((source, edge)) = f.relation() else {
                continue;
            };
            proof_decl! {has_source(p,i as int);}
            let at = postings(&self.positions, source)[0];
            if let Query::Escape(returns) = query {
                graph.constrain(at, !source.exposed(returns));
                proof_decl! {assert(reason(p,t,i as int,query,source,None)==visible(source,returns));}
            }
            let Some(target) = edge else {
                continue;
            };
            let Some(&next) = postings(&self.positions, target).first() else {
                continue;
            };
            if matches!(query, Query::Escape(_)) {
                graph.require(next, at);
                proof_decl! {assert(reason(p,t,i as int,query,target,Some(source))); assert(reason(p,t,i as int,query,target,None)==crosses(f));}
                if let (Node::Object(Object::Local(receiver)), Node::Slot(value)) = (source, target)
                {
                    graph.constrain(next, receiver.0.0 == value.0.0);
                }
                continue;
            }
            graph.require(at, next);
            graph.constrain(next, permit);
            proof_decl! {assert(reason(p,t,i as int,query,source,Some(target))); assert(reason(p,t,i as int,query,target,None)==!permit);}
        }
        proof_decl! { let ghost rules=graph; }
        let kept = graph.greatest();
        let mut fields = super::root::directories();
        if matches!(query, Query::Layout) {
            std::mem::swap(&mut self.fields, &mut fields);
        }
        let checks = Checks {
            arms,
            kept,
            fields,
            recipes: Rc::new(recipes),
        };
        proof_decl! {
            assert forall |b:Seq<bool>| #[trigger] allowed(p,t,b,p.len() as int,query)
                implies crate::dependencies::subset(b,checks.kept@) by { assert(rules.admits(b)); }
            reflects(p,t,checks.kept@,query);
        }
        checks
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),ensures
        old(self).same(*final(self)),out.valid(*final(self),t),
        final(self).reads().len()==old(self).reads().len()+2*old(self)@.len()))]
    pub(super) fn lifetimes(&mut self, t: &TypeTable) -> Lifetimes {
        Lifetimes {
            confined: self.check(t, Query::Escape(true)).kept,
            deferred: self.check(t, Query::Escape(false)).kept,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(t),checks.valid(*self,t),
        ensures binding.selects(self@,t,frame,out)))]
    pub(super) fn capture(
        &self,
        binding: &Binding,
        frame: InstanceId,
        checks: &Lifetimes,
        t: &TypeTable,
    ) -> Capture {
        let mut local = true;
        let mut deferred = true;
        let mut stable = binding.initialized && !binding.uses.writes;
        let mut inline = !binding.repeated;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            local==binding.confined(self@,t,frame,i as int,true),
            deferred==binding.confined(self@,t,frame,i as int,false),
            stable==binding.constant(i as int),inline==binding.owns(i as int)
        ))]
        for i in 0..binding.observers.len() {
            let observer = binding.observers[i];
            let object = Object::Local(OriginId((frame.0, observer.allocation)));
            let (confined, until_return) = self.lifetime(object, checks, t);
            local &= confined;
            deferred &= until_return;
            stable &= !observer.uses.writes;
            inline &= !observer.uses.passes;
        }
        let mode = if binding.observers.is_empty() {
            Mode::Shared
        } else if stable {
            Mode::Snapshot
        } else if local {
            Mode::Frame
        } else if inline && binding.observers.len() == 1 {
            Mode::Owner(binding.observers[0].allocation)
        } else if inline && deferred {
            Mode::OnEscape
        } else {
            Mode::Shared
        };
        let capture = Capture {
            slot: binding.slot,
            scope: binding.scope,
            mode,
            reservation: if binding.initialized {
                None
            } else {
                Some(binding.window)
            },
        };
        proof_decl! {
            reveal(Binding::records);reveal(Binding::selects);
            capture.simulation();
            assert(capture.mode is OnEscape ==> binding.delay(self@,t,frame,binding.observers@.len() as int));
        }
        capture
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(_t),checks.valid(*self,_t),
        ensures out==lifetime(self@,o,_t)))]
    fn lifetime(&self, o: Object, checks: &Lifetimes, _t: &TypeTable) -> (bool, bool) {
        let xs = postings(&self.positions, Node::Object(o));
        match xs.first() {
            Some(&i) => (checks.confined[i], checks.deferred[i]),
            None => (false, false),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(_types),
        ensures old(self).same(*final(self)),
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),old(checks).current(*old(self),t),old(render).sealed(t,old(checks).book()),
        prior matches Some(a) ==> a.source==slot && a.authorized::<I>(old(self)@,t),
        ensures old(self).same(*final(self)),final(checks).current(*final(self),t),
            out is Ok ==> final(render).sealed(t,final(checks).book()),
            out matches Ok((_,v)) ==> (prior matches Some(a) ==> v.site.storage==a.site.storage),
            out matches Ok((e,plan)) ==> e==evidence(published(old(self)@,slot)) && chooses::<I>(old(self)@,slot,t,need,plan,plan.kept)
    ))]
    pub(super) fn select<I: Interner>(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        need: Need,
        prior: Option<&RegisterPlan>,
        checks: &mut Checks,
        render: &mut crate::engine::construction::Pool<I>,
    ) -> Result<(Evidence, RegisterPlan), I::Error> {
        let (value, _, content) = self
            .entries
            .gather(&self.positions, slot, t, &mut checks.arms);
        if let Some(input) = prior {
            let requested = t.authorization(&checks.arms, need);
            let access = match need {
                Need::Guest(ty) if !input.kept => perry_mir::site::Access::Guard(ty),
                _ => requested,
            };
            let plan = RegisterPlan {
                source: slot,
                site: Site::at(input.site.storage, access),
                addressing: input.addressing.share(),
                ..*input
            };
            proof_decl! {assert(input.authorized::<I>(self@,t)); let ghost d=choose |d:Layout| assigned::<I>(self@,slot,t,*input,input.kept,d);
            assert(assigned::<I>(self@,slot,t,plan,input.kept,d));
            assert(chooses::<I>(self@,slot,t,need,plan,input.kept));}
            return Ok((value, plan));
        }
        let mut d = t.decide(&checks.arms, need);
        proof_decl! {
            let ghost base=d;
            let ghost arms=checks.arms@;
            assert(t.decided(arms,need,d));
            let ghost p=self@;
        }
        let object = content.child();
        let reachable = if object.is_some()
            || matches!(
                d.storage.present,
                Storage::Fixed(_) | Storage::Composite(_, _)
            ) {
            let xs = postings(&self.positions, Node::Slot(slot));
            xs.is_empty() || checks.kept[xs[0]]
        } else {
            true
        };
        if let Some(root) = object {
            proof_decl! {let ghost id=root.origin;let ghost ty=root.ty;}
            proof_decl! {
                let ghost all=published(p,slot);
                let ghost xs=all.filter(|f|payload(t,f));
                assert(xs.len()==1);
                all.lemma_filter_contains_rev(|f|payload(t,f),xs[0]);
                p.lemma_filter_contains_rev(|a:Fact|owner(a)==Some(Node::Slot(slot)),xs[0]);
                assert(p.contains(xs[0]));
                assert(listed(p,t,&checks.recipes,Object::Local(id),ty)) by {assert(p[p.index_of(xs[0])]==xs[0]);}
            }
            if let Some(Some(Checked::Projected(body))) = checks.recipes.get(&root.address()) {
                let links = Projection {
                    root,
                    recipes: checks.recipes.clone(),
                };
                d.storage.present = Storage::Composite(body.clone(), Some(links));
                proof_decl! {
                    assert(linked(p,t,d.storage.present,root));
                }
            }
        }
        proof_decl! {assert(restored(p,slot,t,base.storage,d.storage)); }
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
            assert(safe(p,slot,t,d.storage.present));
            assert(selection(p,slot,t,d.storage,kept));
        }
        let addressing = Addressing::for_storage(t, &d.storage, &mut checks.fields);
        let handle = render.intern(t, checks.recipes(), &d.storage)?;
        let site = Site::at(handle, d.access);
        let plan = RegisterPlan {
            source: slot,
            kept,
            site,
            addressing,
            optional: t.wrapper(&d.storage).is_some(),
        };
        proof_decl! { assert(assigned::<I>(p,slot,t,plan,kept,d.storage));assert(chooses::<I>(p,slot,t,need,plan,kept)); }
        Ok((value, plan))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(t),old(checks).current(*old(self),t),
        ensures old(self).fields==final(self).fields,final(checks).book()==old(checks).book(),old(self).same(*final(self)),final(checks).current(*final(self),t),out==safe(old(self)@,slot,t,Storage::Fixed(layout))))]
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
            self@==old(self)@,self.probes()==old(self).probes(),self.positions==old(self).positions,checks.current(*self,t),
            forall |i:int| 0<=i<j ==> valid_origin(old(self)@,#[trigger] row[i],t,layout)
        ))]
        for j in 0..v.len() {
            proof_decl! {assert(row[j as int]==self@[v@[j as int] as int]);}
            let at = v[j];
            if let Fact::Publish(_, Datum::Value(v)) = self.entries.read(at) {
                let Some(o) = v.identity() else { continue };
                let compatible = if matches!(t.kind(v.ty),TyKind::Fixed(a) if a == layout) {
                    proof_decl! {
                        let ghost x=row[j as int];
                        self@.lemma_filter_contains_rev(|f:Fact|owner(f)==Some(Node::Slot(slot)),x);
                        assert(self@[self@.index_of(x)]==x);
                        assert(listed(self@,t,&checks.recipes,o,v.ty));
                    }
                    matches!(
                        checks.recipes.get(&o.address(v.ty)),
                        Some(Some(Checked::Fixed))
                    )
                } else {
                    matches!(
                        self.entries.project(
                            &self.positions,
                            o,
                            t,
                            TyKind::Fixed(layout),
                            &mut checks.arms
                        ),
                        Some(Checked::Fixed)
                    )
                };
                if !compatible {
                    return false;
                }
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(_t),
        ensures old(self).same(*final(self)),final(self).reads().len()==old(self).reads().len()+out.is_some() as int,
            *final(cursor)==*old(cursor)+out.is_some() as int,
            out matches Some(f) ==> owner(f)==Some(n),
            out==(if *old(cursor)<history(old(self)@,n).len() {Some(history(old(self)@,n)[*old(cursor) as int])} else {None})))]
    pub(super) fn next(&mut self, n: Node, cursor: &mut usize, _t: &TypeTable) -> Option<Fact> {
        let v = postings(&self.positions, n);
        let i = *cursor;
        proof_decl! {assert(v@.map_values(|k:usize|old(self)@[k as int])==history(old(self)@,n));}
        if i >= v.len() {
            return None;
        }
        let at = v[i];
        *cursor += 1;
        proof_decl! {self@.lemma_filter_pred(|f:Fact|owner(f)==Some(n),i as int);}
        Some(self.entries.read(at))
    }
    #[cfg(test)]
    pub(super) fn column(&self, i: Slot, side: u8) -> impl Iterator<Item = Fact> + '_ {
        lookup(&self.positions, (i.0, (0, side, 0), 0))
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
        ensures old(self)@.items==final(self)@.items,old(self)@.offers==final(self)@.offers,
            (out matches Some(Checked::Fixed)) == (k matches TyKind::Fixed(a) && permits(old(self)@.items,o,t,a)),
            (out matches Some(Checked::Projected(_)))==complete(t,k,writes(old(self)@.items,o)),
            out matches Some(Checked::Projected(b)) ==> exact(t,k,writes(old(self)@.items,o),*b)
    ))]
    fn project(
        &mut self,
        m: &Positions,
        o: Object,
        t: &TypeTable,
        k: TyKind,
        values: &mut Vec<Ty>,
    ) -> Option<Checked> {
        let mut initial = match k {
            TyKind::RecordLiteral(r) => Initial::Record(t.initial_columns(r)),
            TyKind::ListLiteral | TyKind::PromiseView => Initial::Element(Cell::new()),
            TyKind::Fixed(a) => Initial::Fixed(a, Fields::new()),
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
            assert(initial.accumulated(t,k,xs.take(0)));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self@.items==p,self@.offers==old(self)@.offers,initial.accumulated(t,k,xs.take(j as int))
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
            let (evidence, present, _) = self.gather(m, source, t, values);
            proof_decl! { assert(entry==(w.property,published(p,source))); }
            if let Initial::Fixed(layout, names) = &mut initial {
                if !Self::admits(names, j, w.property, t, *layout, values) {
                    return None;
                }
                proof_decl! {
                    crate::law::extend(prefix,entry,|a:Write|fits(t,*layout,a.0,crate::index::values(t,a.1)));
                    assert(xs.take(j+1) =~= prefix.push(entry));
                }
                continue;
            }
            let child = evidence.child();
            proof_decl! {
                values@.lemma_cardinality_of_empty_set_is_0();
            }
            let empty = matches!(k, TyKind::PromiseView)
                && match w.property {
                    Selector::Rejected => true,
                    Selector::Fulfilled => matches!(evidence, Evidence::Pending),
                    _ => false,
                };
            if !empty && (!present || values.is_empty()) {
                return None;
            }
            match w.property {
                _ if empty => {}
                Selector::Member(Part::Data, Property::Field(key)) => {
                    let Initial::Record(fields) = &mut initial else {
                        return None;
                    };
                    if !fields.write(key, values, child) {
                        return None;
                    }
                    proof_decl! {assert(writes_cell(entry,Some(key)));}
                }
                Selector::Absent(Property::Item(_) | Property::Element) => {
                    if !matches!(k, TyKind::ListLiteral) {
                        return None;
                    }
                }
                Selector::Fulfilled
                | Selector::Member(Part::Data, Property::Item(_) | Property::Element) => {
                    if matches!(k, TyKind::PromiseView) != matches!(w.property, Selector::Fulfilled)
                    {
                        return None;
                    }
                    let Initial::Element(items) = &mut initial else {
                        return None;
                    };
                    items.include(values, child);
                    proof_decl! {
                        broadcast use Seq::<_>::lemma_push_map_commute;
                        assert(writes_cell(entry,None));
                    }
                }
                _ => return None,
            }
            proof_decl! {
                broadcast use Seq::<_>::lemma_push_map_commute;
                append_write(t,prefix,entry,None);
                assert(plain(t,k,entry));
                crate::law::extend(prefix,entry,|a:Write|plain(t,k,a));
                assert(xs.take(j+1) =~= prefix.push(entry));
                let ghost now=initial; if let Initial::Record(r)=now {
                    assert forall |n| #[trigger] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(t,xs.take(j+1),Some(n)) by {
                        append_write(t,prefix,entry,Some(n));
                        if let Initial::Record(prev)=prior {assert(r.has(n)==prev.has(n));}
                    }
                }
                assert(initial.accumulated(t,k,xs.take(j+1)));
            }
        }
        proof_decl! { assert(initial.accumulated(t,k,xs)); }
        let body = match initial {
            Initial::Fixed(..) => return Some(Checked::Fixed),
            Initial::Element(items) if matches!(k, TyKind::PromiseView) => Body::Promise(items),
            Initial::Element(items) => Body::List(items),
            Initial::Record(fields) => {
                proof_decl! {
                    assert((|n|fields.has(n)) =~= (|n|initializes(t,k,Some(n))));
                    assert forall |n| #[trigger] initializes(t,k,Some(n))==fields.has(n) && fields.values(n)==terms(t,xs,Some(n)) by {}
                    assert((|n|fields.values(n)) =~= (|n|terms(t,xs,Some(n))));
                }
                Body::Values(Vec::new(), fields.finish()?)
            }
        };
        proof_decl! {
            unique(t,k,xs,body);
        }
        Some(Checked::Projected(Rc::new(body)))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(one=>requires hash_map_inv(m),indexed(old(self)@.items,m@,t),
        ensures old(self)@.items==final(self)@.items,old(self)@.offers==final(self)@.offers,one.0==evidence(published(old(self)@.items,slot)),one.1==data(old(self)@.items,slot),
            one.2==resident(old(self)@.items,slot,t),
            final(out)@.to_set()==alternatives(old(self)@.items,slot,t),
            final(self)@.reads==old(self)@.reads+published(old(self)@.items,slot)
    ))]
    fn gather(
        &mut self,
        m: &Positions,
        slot: Slot,
        t: &TypeTable,
        out: &mut Vec<Ty>,
    ) -> (Evidence, bool, Evidence) {
        let v = postings(m, Node::Slot(slot));
        proof_decl! {
            let ghost xs=published(self@.items,slot);
            assert(v@.map_values(|i:usize|old(self)@.items[i as int])==xs);
            let ghost ids=xs.map_values(|f:Fact|arm(f));
        }
        out.clear();
        let mut one = Evidence::Pending;
        let mut content = Evidence::Pending;
        let mut present = true;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            one==evidence(xs.take(j as int)),
            content==evidence(xs.take(j as int).filter(|f|payload(t,f))),
            present==all_data(xs.take(j as int)),
            self@.items==old(self)@.items,self@.offers==old(self)@.offers,ordered(out@),out@.to_set()==t.data.flatten(ids.take(j as int)),
            self@.reads==old(self)@.reads+xs.take(j as int)
        ))]
        for j in 0..v.len() {
            let item = self.read(v[j]);
            let sample = match item {
                Fact::Publish(_, Datum::Value(x)) => {
                    extend_types(out, t.alternatives(&x.ty));
                    Evidence::One(x)
                }
                _ => {
                    present = false;
                    Evidence::Mixed
                }
            };
            one = if j == 0 { sample } else { Evidence::Mixed };
            if !matches!(sample, Evidence::One(x) if matches!(t.kind(x.ty),
                TyKind::Void | TyKind::Null | TyKind::Bottom | TyKind::Never))
            {
                content = if matches!(content, Evidence::Pending) {
                    sample
                } else {
                    Evidence::Mixed
                };
            }
            proof_decl! {
                assert(item==xs[j as int]);
                assert(xs.take(j+1) =~= xs.take(j as int).push(item));
                xs.take(j as int).lemma_filter_push(item,|f|payload(t,f));
                crate::law::extend(xs.take(j as int),item,|a:Fact| a matches Fact::Publish(_,Datum::Value(_)));
            }
        }
        (one, present, content)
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
}
