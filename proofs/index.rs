use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::{fact::{facts,Facts,closed,interaction}};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_index_contains,
    Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_filter_push, Seq::<_>::lemma_take_len};
type Row = Seq<Fact>;

type List=Seq<usize>;
type Posts=Map<Bucket,Offsets>;
impl View for Index {
    type V=Row;
    closed spec fn view(&self)->Row { self.entries.items }
}
spec fn offsets(m:Posts,k:Bucket) -> List {
    if m.contains_key(k) {m[k]@} else { Seq::empty() }
}
impl Fact {
    spec fn key(self,t:&TypeTable)->SelectorKey {
        use Property::*;
        match self {
            Self::Site(a)=>match a.property {
                Selector::Capture(k)=>(Topic::Capture,k.0),
                Selector::Member(_,k) | Selector::Has(k) | Selector::Absent(k)=>match k {
                    Field(n)=>match crate::array_position(t.spelling(n)) {Some(i)=>(Topic::Item,i),None=>(Topic::Text,n.0)},
                    Item(i)=>(Topic::Item,i),
                    Symbol(n)=>(Topic::Symbol,n.0),
                    _=>(Topic::Computed,0),
                },
                _=>(Topic::Computed,0),
            },
            _=>ALL,
        }
    }
    spec fn posts(self,t:&TypeTable,k:Bucket)->bool {
        let (n,d)=self.lane();
        k==n.channel(d,ALL) || k==n.channel(d,self.key(t))
    }
    #[verifier::opaque]
    pub(super) closed spec fn candidate(self,t:&TypeTable,b:Self)->bool {
        match (self,b) {
            (Fact::Publish(i,_),Fact::Consume(j,_)) | (Fact::Consume(j,_),Fact::Publish(i,_))=>i==j,
            (Fact::Site(a),Fact::Site(z))=>a.owner()==z.owner() && (a.port is Read)!=(z.port is Read) &&
                (self.key(t).0 is Computed || b.key(t).0 is Computed || self.key(t)==b.key(t)),
            _=>false,
        }
    }
}
spec fn sorted(p:Row,x:List) -> bool {
    &&& forall |i:int| 0<=i<x.len() ==> #[trigger] x[i]<p.len()
    &&& forall |i:int,j:int| 0<=i<j<x.len() ==> #[trigger] x[i] < #[trigger] x[j]
}
spec fn index(t:&TypeTable,p:Row,k:Bucket,x:List) -> bool {
    &&& sorted(p,x)
    &&& x.map_values(|i:usize|p[i as int]) =~= p.filter(|a:Fact|a.posts(t,k))
    &&& forall |i:usize| i < p.len() ==> (#[trigger] x.contains(i) <==> p[i as int].posts(t,k))
}
#[verifier::opaque]
spec fn indexed(p:Row,m:Posts,t:&TypeTable)->bool {
    forall |k:Bucket| index(t,p,k,#[trigger] offsets(m,k))
}
spec fn selected(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List) -> bool {
    &&& sorted(p,x) && sorted(p,y)
    &&& forall |r:usize| #![trigger x.contains(r)] #![trigger y.contains(r)] r<p.len() ==> {
        &&& !(x.contains(r) && y.contains(r))
        &&& (accept(p[r as int]) <==> x.contains(r) || y.contains(r))
    }
}
pub(super) open spec fn owner(f:Fact)->Option<Node> {
    match f {
        Fact::Publish(i,_)=>Some(Node::Slot(i)),
        Fact::Site(w) if w.port is Write=>Some(Node::Object(w.owner())),
        _=>None,
    }
}
pub(super) open spec fn history(p:Row,n:Node)->Row {
    p.filter(|f:Fact| owner(f)==Some(n))
}
broadcast proof fn symmetric(t:&TypeTable,a:Fact,b:Fact,f:Fact)
    requires #[trigger] interaction(t,a,b,f)
    ensures interaction(t,b,a,f), a!=b, a.candidate(t,b), b.candidate(t,a)
{
    broadcast use crate::adapters::interned;
    reveal(Fact::candidate);
    reveal(interaction);
}

spec fn matches(t:&TypeTable,p:Row,a:Fact)->Row { p.filter(|b:Fact| a.candidate(t,b)) }
spec fn productive(t:&TypeTable,a:Fact,b:Fact)->bool {
    exists |f:Fact| #[trigger] interaction(t,a,b,f)
}
spec fn sent(t:&TypeTable,p:Row,a:Fact)->nat { p.filter(|b:Fact|productive(t,a,b)).len() }

/// Each side reads its new premise and each earlier candidate in insertion order.
/// A match costs one insertion attempt even if its consequence is already known.
pub(super) closed spec fn replay(t:&TypeTable,p:Row,start:nat)->(Row,nat) decreases p.len() {
    if p.len()<=start {(seq![],0)} else {
        let q=p.drop_last();
        let a=p.last();
        let (seen,cost)=replay(t,q,start);
        (seen.push(a)+matches(t,q,a), cost+sent(t,q,a))
    }
}
pub(super) closed spec fn observed(t:&TypeTable,l:Log<Fact>,r:Log<Fact>,p:Row,a:Fact,visits:int)->bool {
    let seen=matches(t,p,a);
    &&& l.items.is_prefix_of(r.items)
    &&& forall |b:Fact,f:Fact| p.contains(b) && #[trigger] interaction(t,a,b,f) ==> r.items.contains(f)
    &&& forall |f:Fact| #[trigger] r.items.contains(f) && !l.items.contains(f) ==> exists |b:Fact| p.contains(b) && #[trigger] interaction(t,a,b,f)
    &&& r.reads==l.reads.push(a)+seen && visits==seen.len()
    &&& r.offers==l.offers+sent(t,p,a)<=l.offers+seen.len()
}

impl Index {
    pub(super) open spec fn same(self,y:Index)->bool {
        self@==y@ && self.log().offers==y.log().offers &&
        forall |t:&TypeTable| #[trigger] self.valid(t) ==> y.valid(t)
    }
    pub(super) closed spec fn log(self)->Log<Fact> { self.entries }

    /// The processed prefix satisfies every rule. Outstanding conclusions
    /// already belong to every closed extension of the seed facts.
    pub(super) open spec fn frontier(self,t:&TypeTable,q:Row,z:Self,i:int)->bool {
        let p=z@.take(i);
        let seed=facts(self@).union(facts(q));
        let (reads,offers)=replay(t,p,self@.len());
        &&& 0<=i<=z@.len() && z.through(t,i) && self@.is_prefix_of(p)
        &&& z.log().reads==self.log().reads+reads && z.log().offers==self.log().offers+q.len()+offers
        &&& seed<=facts(z@)
        &&& forall |w:Facts| #[trigger] closed(t,w) && seed<=w ==> facts(z@)<=w
        &&& forall |a:Fact,b:Fact,f:Fact| p.contains(a) && p.contains(b) && #[trigger] interaction(t,a,b,f) ==> z@.contains(f)
    }
    pub(super) proof fn advance(self,t:&TypeTable,q:Row,l:Self,r:Self,i:int,visits:int)
        requires i<l@.len(),self.frontier(t,q,l,i),observed(t,l.log(),r.log(),l@.take(i),l@[i],visits),r.through(t,i+1)
        ensures self.frontier(t,q,r,i+1)
    {
        broadcast use symmetric;
        let p=l@.take(i);
        let a=l@[i];
        let z=r@.take(i+1);
        assert(facts(p)<=facts(l@));
        assert(z =~= p.push(a));
        assert(z.drop_last() =~= p);
        assert(r.log().reads =~= self.log().reads+replay(t,z,self@.len()).0);
        assert(self@.is_prefix_of(z));
    }
    pub(super) open spec fn valid(self,t:&TypeTable)->bool { self.through(t,self@.len() as int) }
    pub(super) closed spec fn through(self,t:&TypeTable,n:int)->bool {
        &&& self.fields.ready(t) && self@.no_duplicates() && hash_map_inv(&self.positions)
        &&& 0<=n<=self@.len()<=usize::MAX && indexed(self@.take(n),self.positions@,t)
    }
}
/// A cursor separates earlier offsets from those still to visit.
spec fn cursor(x:List,i:int,n:int)->bool {
    0<=i<=x.len() && (i>0 ==> x[i-1]<n) && (i<x.len() ==> n<=x[i])
}

proof fn gap(p:Row,t:&TypeTable,a:Fact,x:List,y:List,i:int,j:int,lo:int,hi:int,l:Log<Fact>,r:Log<Fact>)
    requires observed(t,l,r,p.take(lo),a,i+j),
        selected(p,|b:Fact|a.candidate(t,b),x,y),0<=lo<=hi<=p.len()<=usize::MAX,
        cursor(x,i,lo),cursor(y,j,lo),cursor(x,i,hi),cursor(y,j,hi)
    ensures observed(t,l,r,p.take(hi),a,i+j)
    decreases hi
{
    if hi>lo {
        gap(p,t,a,x,y,i,j,lo,hi-1,l,r);
        let k=(hi-1) as usize;
        if x.contains(k) {let h=x.index_of(k);assert(false);}
        if y.contains(k) {let h=y.index_of(k);assert(false);}
        broadcast use symmetric;
        assert(!productive(t,a,p[hi-1]));
        p.lemma_take_succ_push(hi-1);
    }
}
}

verus! {
pub(super) broadcast proof fn distinct(x:Node,y:Node)
    ensures #[trigger] x.bucket()==#[trigger] y.bucket() ==> x==y
{}
}
