use super::dependencies::Dependencies;
use super::fact::Datum;
use super::property::Part;
use super::{
    HashMap, Idx, Slot,
    agenda::Agenda,
    fact::Fact,
    log::Log,
    member::{Access, Object, Port},
    property::{Property, Selector, Value},
};
use crate::engine::types::{Aggregate, Decision, Need, Storage, Ty, TypeTable, extend_types};

type Bucket = ((u32, u32), u64);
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

type Positions = HashMap<Bucket, Offsets>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Evidence {
    Pending,
    One(Value),
    Mixed,
}

enum Offsets {
    Empty,
    Single(usize),
    Shared(Vec<usize>),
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
        Some(Offsets::Single(i)) => std::slice::from_ref(i),
        Some(Offsets::Shared(v)) => v.as_slice(),
        None | Some(Offsets::Empty) => &[],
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
    let v = m.entry(k).or_insert(Offsets::Empty);
    proof_decl! { let ghost prior=v@; }
    match v {
        Offsets::Empty => *v = Offsets::Single(i),
        Offsets::Single(j) => {
            let mut list = Vec::with_capacity(2);
            list.push(*j);
            list.push(i);
            *v = Offsets::Shared(list);
        }
        Offsets::Shared(list) => list.push(i),
    }
    proof_decl! { assert(v@ =~= prior.push(i)); }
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
            let ghost mut out=Seq::<Fact>::empty();
            let ghost mut pos=0int;
        }
        emit(q, a, a, t);
        let (mut i, mut j) = (0, 0);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant 0<=pos<=p.len(),cursor(x@,i as int,pos),cursor(y@,j as int,pos),
                out==p.take(pos).filter(accept),
                out.len()==i+j,image(t,a,facts(out),old(q)@,q@),q.size()<=old(q).size()+out.len()+unary(a),
                self.entries@.items == p.push(a),self.entries@.offers==old(self).entries@.offers+1,
                self.entries@.reads == old(self).entries@.reads + out,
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
                gap(p,accept,x@,y@,u,v,pos,at as int);
                assert(accept(p[at as int]));
                pos=at+1;
                let ghost prev=q@;
            }
            let b = self.entries.read(at);
            emit(q, a, b, t);
            proof_decl! {
                let ghost seen=out;out=out.push(b);
                assert forall |c:Facts| #[trigger] q@.subset_of(c) <==> (old(q)@<=c && covers(t,a,facts(out),c))
                    by {assert(prev.subset_of(c) <==> (old(q)@<=c && covers(t,a,facts(seen),c)));}
            }
        }
        proof_decl! {
            gap(p,accept,x@,y@,i as int,j as int,pos,p.len() as int);
            p.lemma_filter_len(accept);
            assert forall |b:Fact,f:Fact| #[trigger] interaction(t,a,b,f) && b!=a implies out.contains(b)==p.contains(b) by {
                a.covers(b,t,f);
                if p.contains(b) {p.lemma_filter_contains(accept,p.index_of(b));}
                if out.contains(b) {p.lemma_filter_contains_rev(accept,b);}
            }
            assert forall |c:Facts| #[trigger] q@.subset_of(c) <==> (old(q)@<=c && covers(t,a,facts(p),c))
                by { assert(covers(t,a,facts(p),c)==covers(t,a,facts(out),c)); }

        }
        append(&mut self.positions, (g, side), n);
        proof_decl! { let ghost mid=self.positions@; }
        if start != 0 {
            append(&mut self.positions, (g, start + side), n);
        }
        proof_decl! { old(self).update(*self,a,mid,t); }
        Some(i + j)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),
        ensures final(self).valid(t),old(self)@==final(self)@,out.current(*final(self),t)))]
    pub(super) fn check(&mut self, t: &TypeTable) -> Checks {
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
            graph.valid(),graph.size()==n,graph.links()<=i,
            forall |b:Seq<bool>| #[trigger] graph.admits(b) <==> allowed(p,t,m,b,i as int)
        ))]
        for i in 0..n {
            let f = self.entries.read(i);
            match f {
                Fact::Publish(slot, Datum::Value(v)) => {
                    if let Some(o) = v.identity() {
                        let receivers = lookup(&self.positions, o.writers());
                        if let Some(&j) = receivers.first() {
                            proof_decl! { assert(ids(m,Node::Slot(slot)).len()>0);assert(ids(m,Node::Object(o))[0]==j); }
                            let s = lookup(&self.positions, (slot.0, 0))[0];
                            let permit = match t.kind(v.ty).aggregate() {
                                Some(layout) => self.entries.compatible(
                                    &self.positions,
                                    o,
                                    t,
                                    layout,
                                    &mut checks,
                                ),
                                None => true,
                            };
                            graph.require(s, j);
                            graph.constrain(j, permit);
                        } else {
                            proof_decl! { unwritten(p,t,m,o); }
                        }
                    }
                }
                Fact::Site(w) => {
                    if let Port::Write(source) = w.port {
                        if let Some(&j) = lookup(&self.positions, (source.0, 0)).first() {
                            proof_decl! { assert(ids(m,Node::Object(w.object)).len()>0);assert(ids(m,Node::Slot(source))[0]==j); }
                            let object = lookup(&self.positions, w.object.writers())[0];
                            graph.require(object, j);
                        }
                    }
                }
                _ => {}
            }
        }
        proof_decl! {let ghost rules=graph;}
        checks.kept = graph.greatest();
        proof_decl! {
            assert forall |b:Seq<bool>| #[trigger] allowed(p,t,m,b,p.len() as int) implies crate::dependencies::subset(b,checks.kept@) by {
                assert(rules.admits(b));
            }
        }
        checks
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),old(checks).current(*old(self),t),
        ensures final(self).valid(t),old(self)@==final(self)@,final(checks).current(*final(self),t),out==evidence(published(old(self)@,slot))))]
    pub(super) fn elements(&mut self, slot: Slot, t: &TypeTable, checks: &mut Checks) -> Evidence {
        self.entries
            .gather(&self.positions, slot, t, &mut checks.arms)
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(one=>requires old(self).valid(t),
        ensures final(self).valid(t),old(self)@==final(self)@,one==evidence(published(old(self)@,slot)),
            forall |u:&TypeTable| #[trigger] old(self).valid(u) ==> final(self).valid(u),
            final(out)@.to_set()==alternatives(old(self)@,slot,t),
            final(self).reads()==old(self).reads()+published(old(self)@,slot)
    ))]
    pub(super) fn collect(&mut self, slot: Slot, t: &TypeTable, out: &mut Vec<Ty>) -> Evidence {
        self.entries.gather(&self.positions, slot, t, out)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),old(checks).current(*old(self),t),
        ensures final(self).valid(t),old(self)@==final(self)@,final(checks).current(*final(self),t),
            out.0==evidence(published(old(self)@,slot)),selection(old(self)@,slot,t,need,free@,out.1,out.2),
    ))]
    pub(super) fn select(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        need: Need,
        free: &[bool],
        checks: &mut Checks,
    ) -> (Evidence, Decision, bool) {
        let value = self
            .entries
            .gather(&self.positions, slot, t, &mut checks.arms);
        let mut d = t.decide(&checks.arms, need, free);
        proof_decl! { assert(t.decided(checks.arms@,need,free@,d)); }
        let kept = match &d.storage.present {
            Storage::Fixed(_) | Storage::Composite(_) => {
                proof_decl! { reflects(self@,t,self.positions@,checks.kept@,slot); }
                let xs = lookup(&self.positions, (slot.0, 0));
                let reachable = xs.is_empty() || checks.kept[xs[0]];
                reachable
                    && match d.storage.present {
                        Storage::Fixed(shape) => self.supports(slot, t, shape, checks),
                        _ => true,
                    }
            }
            _ => true,
        };
        proof_decl! { assert(kept==retains(self@,slot,t,d.storage.present)); }
        if !kept {
            d = t.generalize(need, d);
        }
        (value, d, kept)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(t),old(checks).current(*old(self),t),
        ensures final(self).valid(t),final(checks).current(*final(self),t),old(self)@==final(self)@,out==safe(old(self)@,slot,t,Storage::Fixed(layout))))]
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
        ensures old(self)@.items==final(self)@.items,one==evidence(published(old(self)@.items,slot)),
            final(out)@.to_set()==alternatives(old(self)@.items,slot,t),
            final(self)@.reads==old(self)@.reads+published(old(self)@.items,slot)
    ))]
    fn gather(&mut self, m: &Positions, slot: Slot, t: &TypeTable, out: &mut Vec<Ty>) -> Evidence {
        let v = publications(m, slot);
        proof_decl! {
            let ghost xs=published(self@.items,slot);
            let ghost ids=xs.map_values(|f:Fact|arm(f));
        }
        out.clear();
        let mut one = Evidence::Pending;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            one==evidence(xs.take(j as int)),
            self@.items==old(self)@.items,ordered(out@),out@.to_set()==t.data.flatten(ids.take(j as int)),
            self@.reads==old(self)@.reads+xs.take(j as int)
        ))]
        for j in 0..v.len() {
            let item = self.read(v[j]);
            one = match item {
                Fact::Publish(_, Datum::Value(x)) => {
                    extend_types(out, t.alternatives(&x.ty));
                    if j == 0 {
                        Evidence::One(x)
                    } else {
                        Evidence::Mixed
                    }
                }
                _ => Evidence::Mixed,
            };
            proof_decl! {
                assert(item==xs[j as int]);
                assert(xs.take(j+1) =~= xs.take(j as int).push(item));
            }
        }
        one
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
    final(q).size()<=old(q).size()+1, a==b ==> final(q).size()<=old(q).size()+unary(a),
    adds(t,a,b,old(q)@,final(q)@)))]
fn emit(q: &mut Agenda, a: Fact, b: Fact, t: &TypeTable) {
    if let Some(f) = a.interact(b, t) {
        proof_decl! { assert(interaction(t,a,b,f)); }
        q.push(f);
    }
}
