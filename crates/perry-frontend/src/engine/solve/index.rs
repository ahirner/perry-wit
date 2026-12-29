use super::fact::Datum;
use super::property::{Part, Provenance};
use super::{
    HashMap, Idx, Slot,
    agenda::Agenda,
    fact::Fact,
    log::Log,
    member::{Access, Object, Port},
    property::{Property, Selector, Value},
};
use crate::engine::types::{Aggregate, Storage, Ty, TypeTable, extend_types};

type Bucket = ((u32, u32), u64);
pub(super) struct Checks {
    pub(super) arms: Vec<Ty>,
    pub(super) known: HashMap<Bucket, (Aggregate, bool)>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Checks {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures forall |s:Row,t:&TypeTable| #[trigger] out.exact(s,t)))]
    pub(super) fn new() -> Self {
        Self {
            arms: Vec::new(),
            known: HashMap::default(),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Object {
    #[cfg_attr(verus_keep_ghost,verus_verify(dual_spec),verus_spec(returns self.writers()))]
    pub(super) fn writers(self) -> Bucket {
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
        proof_decl! {reveal(Seq::filter);}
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
        proof_decl! {reveal(Fact::candidate);}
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

    #[cfg_attr(verus_keep_ghost,verus_spec(one=>requires old(self).valid(t),
        ensures final(self).valid(t),old(self)@==final(self)@,one==evidence(old(self).published(slot)),
            forall |u:&TypeTable| #[trigger] old(self).valid(u) ==> final(self).valid(u),
            final(out)@.to_set()==old(self).alternatives(slot,t),
            final(self).reads()==old(self).reads()+old(self).published(slot)
    ))]
    pub(super) fn collect(&mut self, slot: Slot, t: &TypeTable, out: &mut Vec<Ty>) -> Evidence {
        let v = lookup(&self.positions, (slot.0, 0));
        proof_decl! {
            old(self).column_order(t,slot,v@);
            let ghost xs=old(self).published(slot);
            let ghost ids=xs.map_values(|f:Fact|arm(f));
        }
        out.clear();
        let mut one = Evidence::Pending;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            one==evidence(xs.take(j as int)),
            self@==old(self)@,ordered(out@),out@.to_set()==t.data.flatten(ids.take(j as int)),
            self.reads()==old(self).reads()+xs.take(j as int)
        ))]
        for j in 0..v.len() {
            let item = self.entries.read(v[j]);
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(t),w.port is Write,
        ensures final(self).valid(t),old(self)@==final(self)@,out==covers_write(old(self)@,t,shape,w)))]
    fn fits(
        &mut self,
        pos: usize,
        w: Access,
        t: &TypeTable,
        shape: Aggregate,
        values: &mut Vec<Ty>,
    ) -> bool {
        let Port::Write(source) = w.port else {
            unreachable!()
        };
        self.collect(source, t, values);
        match (shape, w.property) {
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(t),
        ensures final(self).valid(t),old(self)@==final(self)@,out==permits(old(self)@,o,t,shape)))]
    fn permits_layout(
        &mut self,
        o: Object,
        t: &TypeTable,
        shape: Aggregate,
        values: &mut Vec<Ty>,
    ) -> bool {
        let key = o.writers();
        let n = lookup(&self.positions, key).len();
        proof_decl! {
            let ghost row=writes(old(self)@,o);
            let ghost ix=offsets(self.positions@,key);
            assert(index(t,self@,key,ix));
            assert((|a:Fact|a.posts(t,key)) =~= (|a:Fact|a matches Fact::Site(w) && w.port is Write && w.object==o));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.valid(t),self@==old(self)@,n==row.len(),
            forall |i:int| 0<=i<j ==> ((#[trigger] row[i]) matches Fact::Site(w) ==> covers_write(old(self)@,t,shape,w))
        ))]
        for j in 0..n {
            proof_decl! {
                let ghost indices=offsets(self.positions@,key);
                assert(index(t,self@,key,indices));
                self@.lemma_filter_contains_rev(|a:Fact|a.posts(t,key),row[j as int]);
            }
            let at = lookup(&self.positions, key)[j];
            let Fact::Site(w) = self.entries.read(at) else {
                unreachable!()
            };
            if !self.fits(j, w, t, shape, values) {
                return false;
            }
        }
        proof_decl! {
            assert forall |w:Access| #[trigger] self@.contains(Fact::Site(w)) && w.port is Write && w.object==o
                implies covers_write(self@,t,shape,w) by {
                self@.lemma_filter_contains(|a:Fact|a.posts(t,key),self@.index_of(Fact::Site(w)));
                let k=row.index_of(Fact::Site(w));
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).valid(t),old(checks).exact(old(self)@,t),
        ensures final(self).valid(t),final(checks).exact(final(self)@,t),old(self)@==final(self)@,out==safe(old(self)@,slot,t,*shape)))]
    pub(super) fn supports(
        &mut self,
        slot: Slot,
        t: &TypeTable,
        shape: &Storage,
        checks: &mut Checks,
    ) -> bool {
        let Storage::Fixed(layout) = shape else {
            return true;
        };
        let key = (slot.0, 0);
        let n = lookup(&self.positions, key).len();
        proof_decl! { let ghost row=self.published(slot); self.column_order(t,slot,offsets(self.positions@,key)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.valid(t),self@==old(self)@,n==row.len(),checks.exact(self@,t),
            forall |i:int| 0<=i<j ==> valid_origin(old(self)@,#[trigger] row[i],t,*layout)
        ))]
        for j in 0..n {
            proof_decl! {
                self.column_order(t,slot,offsets(self.positions@,key));
                self@.lemma_filter_contains_rev(|f:Fact|f matches Fact::Publish(r,_) && r==slot,row[j as int]);
            }
            let at = lookup(&self.positions, key)[j];
            if let Fact::Publish(_, Datum::Value(v)) = self.entries.read(at) {
                let o = match v.origin {
                    Provenance::Object(id) => Object::Local(id),
                    Provenance::Open => Object::Exposed,
                    _ => continue,
                };
                let lane = o.writers();
                if let Some((saved, ok)) = checks.known.get(&lane) {
                    if saved == layout {
                        if !*ok {
                            return false;
                        }
                        continue;
                    }
                }
                let ok = self.permits_layout(o, t, *layout, &mut checks.arms);
                checks.known.insert(lane, (*layout, ok));
                if !ok {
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

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    final(q).size()<=old(q).size()+1, a==b ==> final(q).size()<=old(q).size()+unary(a),
    adds(t,a,b,old(q)@,final(q)@)))]
fn emit(q: &mut Agenda, a: Fact, b: Fact, t: &TypeTable) {
    if let Some(f) = a.interact(b, t) {
        proof_decl! { assert(interaction(t,a,b,f)); }
        q.push(f);
    }
}
