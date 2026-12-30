use super::dependencies::Dependencies;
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
    Aggregate, Body, Cell, Checked, Child, Fields, Filter, Need, Recipes, Site, Storage, Ty,
    TyKind, TypeTable, extend_types,
};
use perry_mir::capture::{Capture, Mode};

type Identity = (u32, u32);
#[derive(Clone, Copy)]
#[repr(u8)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Topic {
    All,
    Computed,
    Text,
    Symbol,
    Item,
    Capture,
}
type SelectorKey = (Topic, u32);
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ALL: SelectorKey = (Topic::All, 0);

#[derive(Clone, Copy)]
#[repr(u8)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Role {
    Provider,
    Consumer,
}

pub(super) type Bucket = (Identity, (u8, u8, u8), u32);
pub(super) struct Lifetimes {
    confined: Vec<bool>,
    deferred: Vec<bool>,
}

pub(super) struct Checks {
    arms: Vec<Ty>,
    kept: Vec<bool>,
    fields: Fields,
    recipes: Recipes,
}

impl Checks {
    pub(super) fn recipes(&self) -> &Recipes {
        &self.recipes
    }
}

impl Object {
    fn address(self, t: Ty) -> (Identity, u64) {
        match self {
            Self::Exposed => ((0, 0), (u32::MAX as u64 + 1) + t.0 as u64),
            Self::Local(origin) => Child { origin, ty: t }.address(),
        }
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Node {
    Slot(Slot),
    Object(Object),
}

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Query {
    Layout,
    Escape(bool),
}

impl Node {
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

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec),verus_spec(returns self.channel(role,key)))]
    fn channel(self, role: Role, key: SelectorKey) -> Bucket {
        let (id, kind) = match self {
            Self::Slot(i) => (i.0, 0),
            Self::Object(Object::Local(o)) => (o.0, 1),
            Self::Object(Object::Exposed) => ((0, 0), 2),
        };
        (id, (kind, role as u8, key.0 as u8), key.1)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec),verus_spec(returns self.bucket()))]
    pub(super) fn bucket(self) -> Bucket {
        self.channel(Role::Provider, ALL)
    }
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Evidence {
    Pending,
    One(Value),
    Mixed,
}

impl Fact {
    fn offers(self, t: &TypeTable, c: &super::body::Callee) -> bool {
        match c {
            super::body::Callee::Override { expected, .. } => match self {
                Fact::Publish(_, v) => {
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
            super::body::Callee::Callback(_, routes) if routes.check.is_some() => {
                matches!(self,Fact::Publish(_,v) if matches!(t.kind(v.ty),TyKind::Func(_)))
            }
            _ => true,
        }
    }

    fn contributes(self, t: &TypeTable) -> bool {
        !matches!(self,Fact::Publish(_,x) if matches!(t.kind(x.ty),
            TyKind::Void | TyKind::Null | TyKind::Bottom | TyKind::Never))
    }
}

impl Evidence {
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
    fn template(self, t: &TypeTable, c: &super::body::Callee) -> Option<super::TemplateId> {
        use super::body::Callee;
        use crate::engine::types::FuncIdentity;
        let Self::Publish(_, v) = self else {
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
                    TyKind::Func(_) => Receiver::Function,
                    TyKind::Open | TyKind::Dynamic => Receiver::Dynamic,
                    _ => Receiver::Native(v.ty),
                };
                let at = builtins
                    .iter()
                    .position(|arm: &(Receiver, super::TemplateId)| -> bool {
                        match arm.0 {
                            Receiver::Branded(ty, _) => ty == v.ty,
                            Receiver::Typed => t.ty_slice(t.views).contains(&v.ty),
                            other => other == key,
                        }
                    });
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Index {
    entries: Log<Fact>,
    #[cfg(test)]
    pub(super) offers: usize,
    positions: Positions,
    fields: Fields,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fact {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.is_some()==owner(self).is_some(),
        out matches Some((n,_)) ==> owner(self)==Some(n)))]
    pub(super) fn relation(self) -> Option<(Node, Option<Node>)> {
        let (source, Role::Provider) = self.lane() else {
            return None;
        };
        let target = match self {
            Self::Publish(_, v) => match v.identity() {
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
            Self::Site(a) => (
                Node::Object(a.owner()),
                match a.port {
                    Port::Read(_) => Role::Consumer,
                    Port::Write(_) => Role::Provider,
                },
            ),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.key(t)))]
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

#[cfg_attr(verus_keep_ghost, verus_verify, verus_spec(out => requires hash_map_inv(m),ensures out@==offsets(m@,k)))]
fn lookup(m: &Positions, k: Bucket) -> &[usize] {
    match m.get(&k) {
        Some(list) => list.as_slice(),
        None => &[],
    }
}

fn postings(m: &Positions, n: Node) -> &[usize] {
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
            fields: Fields::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self@.len()))]
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    /// The unposted suffix is the FIFO. Insertion suppresses duplicates immediately.
    #[cfg_attr(verus_keep_ghost,verus_spec(n=>requires old(self).valid(_t),closed(_t,facts(old(self)@)),ensures
        n==old(self)@.len(),old(self).frontier(_t,q@,*final(self),n as int)))]
    pub(super) fn seed(&mut self, q: &[Fact], _t: &TypeTable) -> usize {
        let start = self.entries.len();
        proof_decl! {reveal(indexed);}
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.through(_t,start as int),old(self)@.is_prefix_of(self@),
            forall |f:Fact| #[trigger] self@.contains(f) == (old(self)@.contains(f)||q@.take(j as int).contains(f)),self.log().reads==old(self).log().reads,
            self.entries.offers==old(self).log().offers+j))]
        for j in 0..q.len() {
            let a = q[j];
            #[cfg(test)]
            if matches!(a, Fact::Publish(..)) {
                self.offers += 1;
            }

            self.entries.insert(a);
            proof_decl! {
                assert(self@.take(start as int) =~= old(self)@);
            }
        }
        proof_decl! { assert(self@.take(start as int) =~= old(self)@); }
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
        ensures final(self).through(t,n+1),out.0==old(self)@[n as int],old(self)@.is_prefix_of(final(self)@),
            observed(t,old(self).log(),final(self).log(),old(self)@.take(n as int),out.0,out.1 as int)))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(true))]
    pub(super) fn record(&mut self, n: usize, t: &TypeTable) -> (Fact, usize) {
        let a = self.entries.read(n);
        let key = self.register(n, a, t);
        let (x, y) = Self::partners(&self.positions, a, key, t);
        proof_decl! {
            let ghost h=old(self)@;
            let ghost p=h.take(n as int);
            assert(h.take(n+1) =~= p.push(a));
            assert(observed(t,old(self).entries,self.entries,p.take(0),a,0)) by {reveal(Seq::filter);}
            let ghost mut pos=0int;
        }
        let (mut i, mut j) = (0, 0);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant selected(p,|b:Fact|a.candidate(t,b),x@,y@), p==h.take(n as int),h==old(self)@, n<h.len(),
                self.fields.ready(t),0<=pos<=p.len(),cursor(x@,i as int,pos),cursor(y@,j as int,pos),
                self.entries.items.no_duplicates(),self.entries.items.len()<=usize::MAX,
                observed(t,old(self).entries,self.entries,p.take(pos),a,i+j),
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
                gap(p,t,a,x@,y@,u,v,pos,at as int,old(self).entries,self.entries);
                assert(a.candidate(t,p[at as int]));
                let ghost prev=self.entries.items;
            }
            let b = self.entries.read(at);
            let delivery = a.interact(b, t, &mut self.fields);
            if let Some(f) = delivery {
                proof_decl! { assert(interaction(t,a,b,f));assert(productive(t,a,b)); }
                #[cfg(test)]
                if matches!(f, Fact::Publish(..)) {
                    self.offers += 1;
                }
                self.entries.insert(f);
            }
            proof_decl! {
                p.lemma_take_succ_push(at as int);
                assert forall |f:Fact| #[trigger] self.entries.items.contains(f) && !h.contains(f)
                    implies exists |x:Fact| p.take(at+1).contains(x) && #[trigger] interaction(t,a,x,f) by {
                    if !prev.contains(f) {assert(interaction(t,a,b,f));}
                }
                pos=at+1;
            }
        }
        proof_decl! {
            gap(p,t,a,x@,y@,i as int,j as int,pos,p.len() as int,old(self).entries,self.entries);
            assert(self.entries.items.take(n+1) =~= p.push(a));
        }
        (a, i + j)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(_t),
        ensures old(self).same(*final(self)),final(self).log().reads.len()==old(self).log().reads.len()+out.is_some() as int,
            *final(cursor)==*old(cursor)+out.is_some() as int,
            out matches Some(f) ==> owner(f)==Some(n),
            out==(if *old(cursor)<history(old(self)@,n).len() {Some(history(old(self)@,n)[*old(cursor) as int])} else {None})))]
    pub(super) fn next(&mut self, n: Node, cursor: &mut usize, _t: &TypeTable) -> Option<Fact> {
        let v = lookup(&self.positions, n.bucket());
        let i = *cursor;
        proof_decl! {
            reveal(indexed);
            assert((|a:Fact|a.posts(_t,n.bucket())) =~= (|a:Fact|owner(a)==Some(n)));
            assert(v@.map_values(|k:usize|old(self)@[k as int])==history(old(self)@,n));
        }
        if i >= v.len() {
            return None;
        }
        let at = v[i];
        *cursor += 1;
        proof_decl! {self@.lemma_filter_pred(|f:Fact|owner(f)==Some(n),i as int);}
        Some(self.entries.read(at))
    }
}

impl Index {
    /// Terminal storage columns have no semantic readers.
    pub(super) fn project(&mut self, home: Slot, d: Value, _t: &TypeTable) {
        let fact = Fact::Publish(home, d);
        let n = self.entries.len();
        if self.entries.insert(fact) {
            self.register(n, fact, _t);
        }
    }

    pub(super) fn check(&mut self, t: &TypeTable, query: Query) -> Checks {
        let n = self.entries.len();
        let mut graph = Dependencies::new(n);
        let mut recipes = Recipes::default();
        let mut arms = Vec::new();
        for i in 0..n {
            let f = self.entries.read(i);
            let mut permit = true;
            if let (Query::Layout, Fact::Publish(_, v)) = (query, f) {
                if let Some(o) = v.identity() {
                    let k = t.kind(v.ty);
                    if matches!(
                        k,
                        TyKind::ListLiteral | TyKind::PromiseView | TyKind::RecordLiteral(_)
                    ) || matches!(k, TyKind::Fixed(_))
                    {
                        let address = o.address(v.ty);
                        if !recipes.contains_key(&address) {
                            let found = self.entries.project(
                                &self.positions,
                                o,
                                t,
                                k,
                                &mut arms,
                                &mut self.fields,
                            );
                            recipes.insert(address, found);
                        }
                        if matches!(k, TyKind::Fixed(_)) {
                            permit = matches!(recipes.get(&address), Some(Some(Checked::Fixed)));
                        }
                    }
                }
            }
            let Some((source, edge)) = f.relation() else {
                continue;
            };
            let at = postings(&self.positions, source)[0];
            if let Query::Escape(returns) = query {
                graph.constrain(at, !source.exposed(returns));
            }
            let Some(target) = edge else {
                continue;
            };
            let Some(&next) = postings(&self.positions, target).first() else {
                continue;
            };
            if matches!(query, Query::Escape(_)) {
                graph.require(next, at);
                if let (Node::Object(Object::Local(receiver)), Node::Slot(value)) = (source, target)
                {
                    graph.constrain(next, receiver.0.0 == value.0.0);
                }
                continue;
            }
            graph.require(at, next);
            graph.constrain(next, permit);
        }
        let kept = graph.greatest();
        let mut fields = Fields::new();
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

    pub(super) fn lifetimes(&mut self, t: &TypeTable) -> Lifetimes {
        Lifetimes {
            confined: self.check(t, Query::Escape(true)).kept,
            deferred: self.check(t, Query::Escape(false)).kept,
        }
    }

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
        capture
    }

    fn lifetime(&self, o: Object, checks: &Lifetimes, _t: &TypeTable) -> (bool, bool) {
        let xs = postings(&self.positions, Node::Object(o));
        match xs.first() {
            Some(&i) => (checks.confined[i], checks.deferred[i]),
            None => (false, false),
        }
    }

    pub(super) fn resolve(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        c: &super::body::Callee,
        rejected: Option<super::TemplateId>,
    ) -> Option<super::TemplateId> {
        let offsets = postings(&self.positions, Node::Slot(slot));
        use Targets::*;
        let mut targets = Pending;
        for j in 0..offsets.len() {
            let item = self.entries.read(offsets[j]);
            if item.offers(t, c) {
                targets = match (targets, item.template(t, c)) {
                    (_, None) => Unknown,
                    (Pending, Some(x)) => Single(x),
                    (Single(x), Some(y))
                        if x != y && matches!(c, super::body::Callee::Member { .. }) =>
                    {
                        match Self::refine(c, x, y) {
                            Some(guarded) => Single(guarded),
                            None => Unknown,
                        }
                    }
                    (Single(x), Some(y)) if x != y => Conflict(x, y),
                    _ => targets,
                };
            }
        }
        match targets {
            Single(t) => Some(t),
            Conflict(a, b) => Self::refine(c, a, b),
            Pending if !offsets.is_empty() => match c {
                super::body::Callee::Member { .. } => rejected,
                super::body::Callee::Callback(_, routes) if routes.check.is_some() => rejected,
                super::body::Callee::Override { inherited, .. } => Some(*inherited),
                _ => None,
            },
            _ => None,
        }
    }

    fn refine(
        c: &super::body::Callee,
        a: super::TemplateId,
        b: super::TemplateId,
    ) -> Option<super::TemplateId> {
        if let super::body::Callee::Member { builtins, .. } = c {
            use super::body::Receiver;
            if builtins.iter().any(|&(r, t)| {
                !matches!(
                    r,
                    Receiver::Array
                        | Receiver::Text
                        | Receiver::Typed
                        | Receiver::Branded(..)
                        | Receiver::Dynamic
                ) && (t == a || t == b)
            }) {
                return None;
            }
            return builtins
                .iter()
                .find(|(r, _)| *r == Receiver::Dynamic)
                .map(|p| p.1);
        }
        let super::body::Callee::Callback(_, routes) = c else {
            return None;
        };
        let (base, n) = routes.split.as_ref()?;
        let bit = (a.0 ^ b.0).trailing_zeros();
        if bit >= *n || bit >= 32 {
            return None;
        }
        let at = base.0.checked_add(bit)?;
        Some(super::TemplateId(at))
    }

    pub(super) fn factory(
        &mut self,
        slot: Slot,
        _types: &TypeTable,
        frames: &super::instances::Frames,
    ) -> Option<OriginId> {
        let row = postings(&self.positions, Node::Slot(slot));
        let mut found = None;
        for j in 0..row.len() {
            let item = self.entries.read(row[j]);
            let current = match item {
                Fact::Publish(
                    _,
                    Value {
                        origin: Provenance::Object(alias),
                        ..
                    },
                ) => match frames.original(alias) {
                    Some(o)
                        if (o.0.0 as usize) < frames.active.0.len()
                            && !matches!(
                                frames.active.0[o.0.0 as usize],
                                super::instances::Ingress::Dormant
                            ) =>
                    {
                        Some(o)
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some(o) = current {
                if matches!(found,Some(other) if other!=o) {
                    return None;
                }
                found = current;
            }
        }
        found
    }

    pub(super) fn elements(&mut self, slot: Slot, _types: &TypeTable) -> Evidence {
        let v = postings(&self.positions, Node::Slot(slot));
        match v.len() {
            0 => Evidence::Pending,
            1 => match self.entries.read(v[0]) {
                Fact::Publish(_, x) => Evidence::One(x),
                _ => Evidence::Mixed,
            },
            _ => Evidence::Mixed,
        }
    }

    pub(super) fn payload(&mut self, slot: Slot, t: &TypeTable) -> Evidence {
        let v = postings(&self.positions, Node::Slot(slot));
        let mut content = Evidence::Pending;
        for &i in v {
            let item = self.entries.read(i);
            if let Fact::Publish(_, value) = item
                && item.contributes(t)
            {
                if !matches!(content, Evidence::Pending) {
                    return Evidence::Mixed;
                }
                content = Evidence::One(value);
            }
        }
        content
    }

    pub(super) fn select<I: Interner>(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        need: Need,
        prior: Option<&RegisterPlan>,
        checks: &mut Checks,
        render: &mut crate::engine::construction::Pool<I>,
    ) -> Result<(Evidence, RegisterPlan), I::Error> {
        let (value, content) = self
            .entries
            .gather(&self.positions, slot, t, &mut checks.arms);
        if let Some(input) = prior {
            let (_, requested) = t.authorization(&checks.arms, need);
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
            return Ok((value, plan));
        }
        let mut d = t.decide(&checks.arms, need);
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
            if let Some(Some(Checked::Projected(_))) = checks.recipes.get(&root.address()) {
                d.storage.present = Storage::Projected(root);
            }
        }
        let kept = match d.storage.present {
            Storage::Fixed(shape) => reachable && self.supports(slot, t, shape, checks),
            Storage::Composite(_) | Storage::Projected(_) => reachable,
            _ => true,
        };
        if !kept {
            d = t.generalize(need, d);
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
        Ok((value, plan))
    }

    fn supports(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        layout: Aggregate,
        checks: &mut Checks,
    ) -> bool {
        let v = postings(&self.positions, Node::Slot(slot));
        for j in 0..v.len() {
            let at = v[j];
            if let Fact::Publish(_, v) = self.entries.read(at) {
                let Some(o) = v.identity() else { continue };
                let compatible = if matches!(t.kind(v.ty),TyKind::Fixed(a) if a == layout) {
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
                            &mut checks.arms,
                            &mut checks.fields,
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

    #[cfg(test)]
    pub(super) fn column(&self, i: Slot) -> impl Iterator<Item = Fact> + '_ {
        postings(&self.positions, Node::Slot(i))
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

impl Log<Fact> {
    fn project(
        &mut self,
        m: &Positions,
        o: Object,
        t: &TypeTable,
        k: TyKind,
        values: &mut Vec<Ty>,
        dirs: &mut Fields,
    ) -> Option<Checked> {
        let mut body = match k {
            TyKind::RecordLiteral(shape) => {
                Some(Body::Values(Vec::new(), t.initial_columns(shape, dirs)))
            }
            TyKind::ListLiteral => Some(Body::List(Cell::new())),
            TyKind::PromiseView => Some(Body::Promise(Cell::new())),
            TyKind::Fixed(_) => None,
            _ => return None,
        };
        let v = postings(m, Node::Object(o));
        for j in 0..v.len() {
            let Fact::Site(w) = self.read(v[j]) else {
                unreachable!()
            };
            let Port::Write(source) = w.port else {
                unreachable!()
            };
            let (evidence, _) = self.gather(m, source, t, values);
            if let TyKind::Fixed(layout) = k {
                if !Self::admits(dirs, j, w.property, t, layout, values) {
                    return None;
                }
                continue;
            }
            if !Self::include(body.as_mut().unwrap(), w.property, evidence, values) {
                return None;
            }
        }
        let Some(body) = body else {
            return Some(Checked::Fixed);
        };
        if let Body::Values(_, record) = &body {
            if !record.complete() {
                return None;
            }
        }
        Some(Checked::Projected(Box::new(body)))
    }

    fn include(body: &mut Body, property: Selector, evidence: Evidence, values: &[Ty]) -> bool {
        let child = evidence.child();
        match (body, property) {
            (Body::Promise(_), Selector::Rejected) => true,
            (Body::Promise(_), Selector::Fulfilled) if matches!(evidence, Evidence::Pending) => {
                true
            }
            _ if values.is_empty() => false,
            (Body::List(_), Selector::Absent(Property::Item(_) | Property::Element)) => true,
            (Body::Values(_, r), Selector::Member(Part::Data, Property::Field(key))) => {
                r.write(key, values, child)
            }
            (Body::List(v), Selector::Member(Part::Data, k)) => {
                if !matches!(k, Property::Item(_) | Property::Element) {
                    return false;
                }
                v.include(values, child);
                true
            }
            (Body::Promise(v), Selector::Fulfilled) => {
                v.include(values, child);
                true
            }
            _ => false,
        }
    }

    fn gather(
        &mut self,
        m: &Positions,
        slot: Slot,
        t: &TypeTable,
        out: &mut Vec<Ty>,
    ) -> (Evidence, Evidence) {
        let v = postings(m, Node::Slot(slot));
        out.clear();
        let mut one = Evidence::Pending;
        let mut content = Evidence::Pending;
        for j in 0..v.len() {
            let item = self.read(v[j]);
            let Fact::Publish(_, value) = item else {
                unreachable!()
            };
            extend_types(out, t.alternatives(&value.ty));
            let sample = Evidence::One(value);
            one = if j == 0 { sample } else { Evidence::Mixed };
            if item.contributes(t) {
                content = if matches!(content, Evidence::Pending) {
                    sample
                } else {
                    Evidence::Mixed
                };
            }
        }
        (one, content)
    }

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
