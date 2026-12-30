use super::dependencies::Dependencies;
use super::fact::Datum;
use super::property::Part;
use super::root::{Addressing, RegisterPlan};
use super::{
    HashMap, Idx, Slot,
    fact::Fact,
    log::Log,
    member::{Access, Object, Port},
    property::{Property, Provenance, Selector, Value},
};
use super::{InstanceId, TemplateId, bindings::Binding};
use crate::engine::construction::Interner;
use crate::engine::postings::Offsets;
use crate::engine::relation::OriginId;
use crate::engine::types::{
    Aggregate, Body, Cell, Checked, Child, Columns, Fields, Filter, Need, Recipes, Site, Storage,
    Ty, TyKind, TypeTable, extend_types,
};
#[cfg(verus_keep_ghost)]
use perry_mir::Carrier;
use perry_mir::capture::{Capture, Mode};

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
    recipes: Recipes,
}

impl Checks {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec),verus_spec(returns self.recipes()))]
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

#[derive(Clone, Copy)]
enum Targets {
    Pending,
    Unknown,
    Single(TemplateId),
    Conflict(TemplateId, TemplateId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Evidence {
    Pending,
    One(Value),
    Mixed,
}

impl Fact {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==offered(t,self,*c)))]
    fn offers(self, t: &TypeTable, c: &super::body::Callee) -> bool {
        proof_decl! {reveal(offered);}
        match c {
            super::body::Callee::Override { expected, .. } => match self {
                Fact::Publish(_, Datum::Value(v)) => {
                    v.origin != Provenance::Missing
                        && !matches!((expected, v.origin), (Some((owner,name)), Provenance::Inherited(o,n)) if *owner==o && *name==n)
                        && matches!(
                            t.kind(v.ty),
                            TyKind::Func(_)
                                | TyKind::Dynamic
                                | TyKind::Open
                                | TyKind::Signature { .. }
                                | TyKind::ClassConstructor(_)
                        )
                }
                _ => true,
            },
            super::body::Callee::Member { .. } => self.contributes(t),
            _ => true,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==payload(t,self)))]
    fn contributes(self, t: &TypeTable) -> bool {
        !matches!(self,Fact::Publish(_,Datum::Value(x)) if matches!(t.kind(x.ty),
            TyKind::Void | TyKind::Null | TyKind::Bottom | TyKind::Never))
    }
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
}

impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.callable(t,*c)))]
    fn template(self, t: &TypeTable, c: &super::body::Callee) -> Option<super::TemplateId> {
        use super::body::Callee;
        use crate::engine::types::FuncIdentity;
        let Self::Publish(_, Datum::Value(v)) = self else {
            return None;
        };
        let kind = t.kind(v.ty);
        match c {
            Callee::Direct(t) => return Some(*t),
            Callee::Override { shadowed, .. } => {
                return if matches!(kind, TyKind::Func(_)) {
                    Some(*shadowed)
                } else {
                    None
                };
            }
            Callee::Member { builtins, property } => {
                use super::body::Receiver;
                let key = match kind {
                    TyKind::ListLiteral
                    | TyKind::Fixed(Aggregate::Array(_) | Aggregate::Tuple(_)) => Receiver::Array,
                    TyKind::Literal(_) | TyKind::Scalar(perry_mir::Primitive::String) => {
                        Receiver::Text
                    }
                    _ => Receiver::Native(v.ty),
                };
                let at = builtins.iter().position(
                    #[cfg_attr(verus_keep_ghost, verus_spec(yes=>ensures yes==(arm.0==key)))]
                    |arm: &(Receiver, super::TemplateId)| -> bool { arm.0 == key },
                );
                proof_decl! {
                    let ghost keys=builtins@.map_values(|p:(Receiver,super::TemplateId)| p.0);
                    keys.index_of_first_ensures(key);
                    if let Some(i)=at {assert(keys[i as int]==key);}
                    assert(match at {Some(i)=>keys.index_of_first(key)==Some(i as int),None=>keys.index_of_first(key)==None});
                }
                return Some(match at {
                    Some(i) => builtins[i].1,
                    None => *property,
                });
            }
            Callee::Callback(..) => {}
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
    #[cfg(test)]
    pub(super) offers: usize,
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
                Node::Object(a.owner()),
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
        assert forall |p:Row,t:&TypeTable| #[trigger] indexed(p,m@,t) implies
            offsets(m@,n.bucket()).map_values(|i:usize|p[i as int])==history(p,n) by {
            assert((|a:Fact|a.posts(t,n.bucket())) =~= (|a:Fact|owner(a)==Some(n)));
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
            #[cfg(test)]
            offers: 0,
            positions: HashMap::default(),
            fields: super::root::directories(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self@.len()))]
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    /// The unposted suffix is the FIFO. Insertion suppresses duplicates immediately.
    #[cfg_attr(verus_keep_ghost,verus_spec(n=>requires old(self).valid(_t),ensures
        n==old(self)@.len(),final(self).through(_t,n as int),
        old(self).cut(q@).seeded(final(self).log())))]
    pub(super) fn seed(&mut self, q: &[Fact], _t: &TypeTable) -> usize {
        let start = self.entries.len();
        proof_decl! {reveal(indexed);}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.through(_t,start as int),old(self)@.is_prefix_of(self@),
            facts(self@)==facts(old(self)@).union(facts(q@.take(j as int))),self.reads()==old(self).reads(),
            self.probes()==old(self).probes()+j))]
        for j in 0..q.len() {
            let a = q[j];
            #[cfg(test)]
            if matches!(a, Fact::Publish(_, Datum::Value(_)) | Fact::Declare(..)) {
                self.offers += 1;
            }
            proof_decl! { let ghost prev=self@; }
            self.entries.insert(a);
            proof_decl! {
                assert(self@.take(start as int) =~= old(self)@);
                assert(facts(self@) =~= facts(prev).insert(a));
                assert(facts(q@.take(j+1)) =~= facts(q@.take(j as int)).insert(a));
            }
        }
        start
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).through(t,n as int),n<old(self)@.len(),old(self)@[n as int]==a,
        ensures final(self).through(t,n+1),final(self).entries==old(self).entries,out==a.key(t)))]
    fn register(&mut self, n: usize, a: Fact, t: &TypeTable) -> SelectorKey {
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
            let ghost p=old(self)@.take(n as int);
            let ghost z=self@.take(n+1);
            assert(z =~= p.push(a));
            assert forall |k:Bucket| index(t,z,k,#[trigger] offsets(self.positions@,k)) by {
                let x=offsets(old(self).positions@,k);
                let y=offsets(self.positions@,k);
                assert(y==if a.posts(t,k){x.push(n)}else{x});
                let v=x.map_values(|i:usize|p[i as int]);
                assert(y.map_values(|i:usize|z[i as int]) =~= if a.posts(t,k){v.push(a)}else{v});
            }
        }
        key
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).through(t,n as int),n<old(self)@.len(),
        ensures final(self).through(t,n+1),final(self)@.no_duplicates(),out.0==old(self)@[n as int],
            rules(t).step(old(self).log(),final(self).log(),n as int,out.1)))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn record(&mut self, n: usize, t: &TypeTable) -> (Fact, usize) {
        let a = self.entries.read(n);
        let key = self.register(n, a, t);
        let (x, y) = Self::partners(&self.positions, a, key, t);
        proof_decl! {
            legal(t);
            let ghost r=rules(t);
            let ghost h=old(self)@;
            let ghost p=h.take(n as int);
            assert(h.take(n+1) =~= p.push(a));
            assert(!p.contains(a)) by {
                if p.contains(a) {let k=p.index_of(a);assert(h[k]==a);}
            }
            let ghost accept=|b:Fact|a.candidate(t,b);
            assert(p.take(0) =~=Seq::<Fact>::empty());
            assert(crate::law::row(p.take(0),a,r.query)==Seq::<Fact>::empty() &&
                r.count(p.take(0),a)==r.active(a,a) as nat) by {reveal(Seq::filter);}
            let ghost mut pos=0int;
        }
        if let Fact::Declare(i, part, key) = a {
            proof_decl! { assert((r.yields)(a,a,crate::fact::projection(i,part,key))); assert(r.active(a,a)); }
            self.entries
                .insert(Fact::Publish(i, Datum::Descriptor(part, key.unresolved())));
        }
        let (mut i, mut j) = (0, 0);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant crate::root::current(&self.fields,t),0<=pos<=p.len(),cursor(x@,i as int,pos),cursor(y@,j as int,pos),
                self.entries@.items.no_duplicates(),self.entries@.items.len()<=usize::MAX,
                r.observed(old(self).entries@,self.entries@,p.take(pos),a,i+j),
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
                gap(p,t,a,x@,y@,u,v,pos,at as int,old(self).entries@,self.entries@);
                assert(accept(p[at as int]));
                let ghost prev=facts(self.entries@.items);
            }
            let b = self.entries.read(at);
            let delivery = a.interact(b, t, &mut self.fields);
            if let Some(f) = delivery {
                proof_decl! { assert((r.yields)(a,b,f)); assert(r.active(a,b)); }
                #[cfg(test)]
                if matches!(f, Fact::Publish(_, Datum::Value(_)) | Fact::Declare(..)) {
                    self.offers += 1;
                }
                self.entries.insert(f);
            }
            proof_decl! {
                p.lemma_take_succ_push(at as int);
                assert forall |f:Fact| #[trigger] self.entries@.items.contains(f) <==> (h.contains(f) || r.effect(p.take(at+1),a,f))
                    by {assert(prev.contains(f) <==> (h.contains(f) || r.effect(p.take(at as int),a,f)));}
                pos=at+1;
            }
        }
        proof_decl! {
            gap(p,t,a,x@,y@,i as int,j as int,pos,p.len() as int,old(self).entries@,self.entries@);
            assert(self.entries@.items.take(n+1) =~= p.push(a));
        }
        (a, i + j)
    }

    /// Terminal storage columns have no semantic readers.
    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(self).valid(_t),home.0.1>=crate::engine::relation::LOCAL_LIMIT,
        ensures final(self).valid(_t),final(self)@==if old(self)@.contains(Fact::Publish(home,d)){
            old(self)@
        }else{old(self)@.push(Fact::Publish(home,d))},
        forall |i:Slot| i.0.1<crate::engine::relation::LOCAL_LIMIT ==> #[trigger] published(final(self)@,i)==published(old(self)@,i)))]
    pub(super) fn project(&mut self, home: Slot, d: Datum, _t: &TypeTable) {
        let fact = Fact::Publish(home, d);
        let n = self.entries.len();
        if self.entries.insert(fact) {
            proof_decl! {assert(self@.take(n as int) =~= old(self)@);}
            self.register(n, fact, _t);
            proof_decl! {broadcast use unrelated;}
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),
        ensures old(self).same(*final(self)),
           !(query is Layout) ==> final(self).reads().len()==old(self).reads().len()+old(self)@.len(),
           match query {
              Query::Layout=>out.current(final(self)@,t) && hash_map_inv(out.recipes()),
              Query::Escape(_)=>out.solves(old(self)@,t,query)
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
            forall |x:usize,y:Option<usize>| #[trigger] graph.rule(x,y) <==>
                exists |j:int| 0<=j<i && #[trigger] reason(p,t,j,query,x,y)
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
                proof_decl! {assert(visible(source,returns) ==> reason(p,t,i as int,query,at,None));}
            }
            let Some(target) = edge else {
                continue;
            };
            let Some(&next) = postings(&self.positions, target).first() else {
                continue;
            };
            if matches!(query, Query::Escape(_)) {
                graph.require(next, at);
                proof_decl! {assert(reason(p,t,i as int,query,next,Some(at))); assert(crosses(f) ==> reason(p,t,i as int,query,next,None));}
                if let (Node::Object(Object::Local(receiver)), Node::Slot(value)) = (source, target)
                {
                    graph.constrain(next, receiver.0.0 == value.0.0);
                }
                continue;
            }
            graph.require(at, next);
            graph.constrain(next, permit);
            proof_decl! {assert(reason(p,t,i as int,query,at,Some(next))); assert(reason(p,t,i as int,query,next,None)==!permit);}
        }
        proof_decl! { assert(graph.rules() =~= reasons(p,t,query)); }
        let kept = graph.greatest();
        let mut fields = super::root::directories();
        if matches!(query, Query::Layout) {
            std::mem::swap(&mut self.fields, &mut fields);
        }
        Checks {
            arms,
            kept,
            fields,
            recipes,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),ensures
        old(self).same(*final(self)),out.valid(final(self)@,t),
        final(self).reads().len()==old(self).reads().len()+2*old(self)@.len()))]
    pub(super) fn lifetimes(&mut self, t: &TypeTable) -> Lifetimes {
        Lifetimes {
            confined: self.check(t, Query::Escape(true)).kept,
            deferred: self.check(t, Query::Escape(false)).kept,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(t),checks.valid(self@,t),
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(_t),checks.valid(self@,_t),
        ensures out==lifetime(self@,o,_t)))]
    fn lifetime(&self, o: Object, checks: &Lifetimes, _t: &TypeTable) -> (bool, bool) {
        let xs = postings(&self.positions, Node::Object(o));
        match xs.first() {
            Some(&i) => (checks.confined[i], checks.deferred[i]),
            None => (false, false),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),
        ensures old(self).same(*final(self)),out==dispatch(published(old(self)@,slot),t,*c),
            final(self).reads().len()==old(self).reads().len()+published(old(self)@,slot).len()))]
    pub(super) fn resolve(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        c: &super::body::Callee,
    ) -> Option<super::TemplateId> {
        let offsets = postings(&self.positions, Node::Slot(slot));
        use Targets::*;
        let mut targets = Pending;
        proof_decl! {
            reveal(dispatch);
            let ghost xs=published(self@,slot);
            let ghost consider=|f:Fact|offered(t,f,*c);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.valid(t),old(self).same(*self),
            targets==classify(xs.take(j as int).filter(consider),t,*c),
            self.reads().len()==old(self).reads().len()+j
        ))]
        for j in 0..offsets.len() {
            let item = self.entries.read(offsets[j]);
            if item.offers(t, c) {
                targets = match (targets, item.template(t, c)) {
                    (_, None) => Unknown,
                    (Pending, Some(x)) => Single(x),
                    (Single(x), Some(y)) if x != y => Conflict(x, y),
                    _ => targets,
                };
            }
            proof_decl! {
                let ghost row=xs.take(j as int).filter(consider);
                let ghost f=|v:Fact|v.callable(t,*c);
                crate::law::extend(row,item,|v:Fact|f(v).is_some());
                row.lemma_filter_push(item,|v|f(v)!=f(row.push(item)[0]));
            }
        }
        match targets {
            Single(t) => Some(t),
            Conflict(a, b) => Self::refine(c, a, b),
            Pending if !offsets.is_empty() => match c {
                super::body::Callee::Override { inherited, .. } => Some(*inherited),
                _ => None,
            },
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==refine(*c,a,b),
        out matches Some(k) ==> separates(*c,a,b,k)))]
    fn refine(
        c: &super::body::Callee,
        a: super::TemplateId,
        b: super::TemplateId,
    ) -> Option<super::TemplateId> {
        let super::body::Callee::Callback(_, Some((base, n))) = c else {
            return None;
        };
        let bit = (a.0 ^ b.0).trailing_zeros();
        if bit >= *n || bit >= 32 {
            return None;
        }
        let at = base.0.checked_add(bit)?;
        proof_decl! {
            vstd::std_specs::bits::axiom_u32_trailing_zeros(a.0^b.0);
            let ghost x=a.0;
            let ghost y=b.0;
            assert(((x^y)>>bit)&1u32==1u32);
            assert((x & (1u32<<bit)!=0)!=(y & (1u32<<bit)!=0)) by(bit_vector)
                requires bit<32,((x^y)>>bit)&1u32==1u32;
        }
        Some(super::TemplateId(at))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(_types),
        ensures old(self).same(*final(self)),
            consensus(published(old(self)@,slot),names@,active@,out),
            final(self).reads().len()<=old(self).reads().len()+published(old(self)@,slot).len()))]
    pub(super) fn factory(
        &mut self,
        slot: Slot,
        _types: &TypeTable,
        names: &[OriginId],
        active: &[bool],
    ) -> Option<OriginId> {
        let row = postings(&self.positions, Node::Slot(slot));
        let mut found = None;
        proof_decl! {let ghost owners=published(self@,slot).map_values(|f|live_origin(names@,active@,f));}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.valid(_types),old(self).same(*self),self.reads().len()==old(self).reads().len()+j,
            found is Some ==> owners.take(j as int).contains(found),
            forall |i:int| 0<=i<j && (#[trigger] owners[i]) is Some ==> owners[i]==found))]
        for j in 0..row.len() {
            let item = self.entries.read(row[j]);
            let current = match item {
                Fact::Publish(
                    _,
                    Datum::Value(Value {
                        origin: Provenance::Object(alias),
                        ..
                    }),
                ) => match alias.original(names) {
                    Some(o) if (o.0.0 as usize) < active.len() && active[o.0.0 as usize] => Some(o),
                    _ => None,
                },
                _ => None,
            };
            proof_decl! {assert(current==owners[j as int]);}
            if let Some(o) = current {
                if matches!(found,Some(other) if other!=o) {
                    proof_decl! {
                        let ghost k=owners.take(j as int).lemma_contains_to_index(found);
                        assert(owners[k]==found && owners.contains(current));
                    }
                    return None;
                }
                found = current;
            }
        }
        proof_decl! {
            assert(owners.take(owners.len() as int) =~= owners);
            assert forall |id:OriginId| #[trigger] owners.contains(Some(id)) implies found==Some(id) by {
                owners.lemma_contains_to_index(Some(id));
            }
        }
        found
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(_types),
        ensures old(self).same(*final(self)),
            out==evidence(published(old(self)@,slot)),
            final(self).reads().len()==old(self).reads().len()+if published(old(self)@,slot).len()==1 {1int} else {0int}))]
    pub(super) fn elements(&mut self, slot: Slot, _types: &TypeTable) -> Evidence {
        let v = postings(&self.positions, Node::Slot(slot));
        match v.len() {
            0 => Evidence::Pending,
            1 => match self.entries.read(v[0]) {
                Fact::Publish(_, Datum::Value(x)) => Evidence::One(x),
                _ => Evidence::Mixed,
            },
            _ => Evidence::Mixed,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),old(checks).current(old(self)@,t),old(render).sealed(t,old(checks).recipes()),
        prior matches Some(a) ==> a.source==slot && a.authorized::<I>(old(self)@,t),
        ensures old(self).same(*final(self)),final(checks).current(final(self)@,t),
            out is Ok ==> final(render).sealed(t,final(checks).recipes()),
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
            proof_decl! {
                let ghost d=choose |d:Layout| assigned::<I>(self@,slot,t,*input,input.kept,d);
                assert(assigned::<I>(self@,slot,t,plan,input.kept,d));
            }
            return Ok((value, plan));
        }
        let mut d = t.decide(&checks.arms, need);
        proof_decl! {let ghost base=d;let ghost p=self@;}
        let object = content.child();
        let reachable = if object.is_some()
            || matches!(d.storage.present, Storage::Fixed(_) | Storage::Composite(_))
        {
            let xs = postings(&self.positions, Node::Slot(slot));
            xs.is_empty() || checks.kept[xs[0]]
        } else {
            true
        };
        if let Some(root) = object {
            proof_decl! {
                let ghost all=published(p,slot);
                let ghost xs=all.filter(|f|payload(t,f));
                all.lemma_filter_contains_rev(|f|payload(t,f),xs[0]);
                p.lemma_filter_contains_rev(|a:Fact|owner(a)==Some(Node::Slot(slot)),xs[0]);
                assert(p[p.index_of(xs[0])]==xs[0]);
            }
            if let Some(Some(Checked::Projected(_))) = checks.recipes.get(&root.address()) {
                d.storage.present = Storage::Projected(root);
            }
        }
        proof_decl! {assert(restored(p,slot,t,base.storage,d.storage)); }
        let kept = match d.storage.present {
            Storage::Fixed(shape) => reachable && self.supports(slot, t, shape, checks),
            Storage::Composite(_) | Storage::Projected(_) => reachable,
            _ => true,
        };
        if !kept {
            d = t.generalize(need, d);
        }
        proof_decl! {
            reveal(exact);
            assert(selection(p,slot,t,d.storage,kept));
        }
        let addressing = Addressing::for_storage(t, &d.storage, &mut checks.fields);
        let handle = render.intern(t, &checks.recipes, &d.storage)?;
        let site = Site::at(handle, d.access);
        let plan = RegisterPlan {
            source: slot,
            kept,
            site,
            addressing,
            optional: t.wrapper(&d.storage).is_some(),
        };
        proof_decl! { assert(assigned::<I>(p,slot,t,plan,kept,d.storage)); }
        Ok((value, plan))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(t),old(checks).current(old(self)@,t),
        ensures old(self).fields==final(self).fields,final(checks).recipes==old(checks).recipes,old(self).same(*final(self)),final(checks).current(final(self)@,t),out==safe(old(self)@,slot,t,Storage::Fixed(layout))))]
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
            self@==old(self)@,self.probes()==old(self).probes(),self.positions==old(self).positions,checks.current(self@,t),
            forall |i:int| 0<=i<j ==> valid_origin(old(self)@,#[trigger] row[i],t,layout)
        ))]
        for j in 0..v.len() {
            let at = v[j];
            if let Fact::Publish(_, Datum::Value(v)) = self.entries.read(at) {
                let Some(o) = v.identity() else { continue };
                let compatible = if matches!(t.kind(v.ty),TyKind::Fixed(a) if a == layout) {
                    proof_decl! {
                        let ghost x=row[j as int];
                        self@.lemma_filter_contains_rev(|f:Fact|owner(f)==Some(Node::Slot(slot)),x);
                        assert(self@[self@.index_of(x)]==x);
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
            assessed(old(self)@.items,t,o,k,out)
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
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
            let ghost xs=writes(t,p,o);
            assert(initial.accumulated(t,k,xs.take(0))) by { reveal(terms); }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self@.items==p,self@.offers==old(self)@.offers,initial.accumulated(t,k,xs.take(j as int))
        ))]
        for j in 0..v.len() {
            proof_decl! {
                p.lemma_filter_pred(|f:Fact|owner(f)==Some(Node::Object(o)),j as int);
                let ghost entry=xs[j as int];
                let ghost prefix=xs.take(j as int);
                assert(xs.take(j+1) =~= prefix.push(entry));
                let ghost prior=initial;
            }
            let Fact::Site(w) = self.read(v[j]) else {
                unreachable!()
            };
            let Port::Write(source) = w.port else {
                unreachable!()
            };
            let (evidence, present, _) = self.gather(m, source, t, values);
            proof_decl! { assert(entry==(w.property,t.sample(published(p,source)))); }
            if let Initial::Fixed(layout, names) = &mut initial {
                if !Self::admits(names, j, w.property, t, *layout, values) {
                    return None;
                }
                proof_decl! {
                    crate::law::extend(prefix,entry,|a:Write|fits(t,*layout,a.0,a.1.values));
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
                    proof_decl! {assert(writes_cell(entry,None));}
                }
                _ => return None,
            }
            proof_decl! {
                broadcast use append_write;
                assert(plain(t,k,entry));
                crate::law::extend(prefix,entry,|a:Write|plain(t,k,a));
                let ghost now=initial; if let Initial::Record(r)=now {
                    assert forall |n| #[trigger] r.has(n)==initializes(t,k,Some(n)) && r.values(n)==terms(t,xs.take(j+1),Some(n)) by {
                        if let Initial::Record(prev)=prior {assert(r.has(n)==prev.has(n));}
                    }
                }
            }
        }
        proof_decl! { assert(xs.take(v@.len() as int) =~= xs); assert(initial.accumulated(t,k,xs)); }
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
            assert(complete(t,k,xs));
            unique(t,k,xs,body);
        }
        Some(Checked::Projected(Box::new(body)))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(one=>requires hash_map_inv(m),indexed(old(self)@.items,m@,t),
        ensures old(self)@.items==final(self)@.items,old(self)@.offers==final(self)@.offers,
            t.sample(published(old(self)@.items,slot))==(Sample{values:final(out)@.to_set(),single:one.0,data:one.1}),
            one.2==resident(old(self)@.items,slot,t),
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
            let ghost ids=xs.map_values(|f:Fact|arm(f));
        }
        out.clear();
        let mut one = Evidence::Pending;
        let mut content = Evidence::Pending;
        let mut present = true;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            t.sample(xs.take(j as int)).single==one,t.sample(xs.take(j as int)).data==present,
            out@.to_set()==t.data.flatten(ids.take(j as int)),
            content==evidence(xs.take(j as int).filter(|f|payload(t,f))),
            self@.items==old(self)@.items,self@.offers==old(self)@.offers,ordered(out@),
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
            if item.contributes(t) {
                content = if matches!(content, Evidence::Pending) {
                    sample
                } else {
                    Evidence::Mixed
                };
            }
            proof_decl! {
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
