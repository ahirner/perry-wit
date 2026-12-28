use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::ordered;
use crate::fact::{interaction,image,covers,transition,Facts,facts};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push,Seq::<_>::lemma_take_len};
pub(super) open spec fn unary(a:Fact)->nat { if a is Declare {1} else {0} }
spec fn adds(t:&TypeTable,a:Fact,b:Fact,q:Facts,r:Facts)->bool {
    crate::law::generated(q,r,|c:Facts|forall |f:Fact| #[trigger] interaction(t,a,b,f) ==> c.contains(f))
}
proof fn advance_pair(t:&TypeTable,a:Fact,v:Row,q:Facts,r:Facts,z:Facts,b:Fact)
    requires image(t,a,facts(v),q,r),adds(t,a,b,r,z)
    ensures image(t,a,facts(v.push(b)),q,z)
{
    assert forall |c:Facts| #[trigger] z.subset_of(c) <==> (q<=c && covers(t,a,facts(v.push(b)),c)) by {
        assert(r.subset_of(c) <==> (q<=c && covers(t,a,facts(v),c)));
    }
}
proof fn complete(t:&TypeTable,p:Row,a:Fact,q:Facts,r:Facts)
    requires image(t,a,facts(p.filter(|b:Fact|a.candidate(t,b))),q,r)
    ensures image(t,a,facts(p),q,r)
{
    let key=|b:Fact|a.candidate(t,b);
    let s=p.filter(key);
    assert forall |b:Fact,f:Fact| #[trigger] interaction(t,a,b,f) && b!=a implies s.contains(b)==p.contains(b) by {
        a.covers(b,t,f);
        if p.contains(b) {p.lemma_filter_contains(key,p.index_of(b));}
        if s.contains(b) {p.lemma_filter_contains_rev(key,b);}
    }
    assert forall |c:Facts| #[trigger] r.subset_of(c) <==> (q<=c && covers(t,a,facts(p),c)) by {
        assert(covers(t,a,facts(p),c)==covers(t,a,facts(s),c));
    }
}
type Row=Seq<Fact>;
type List=Seq<usize>;
type Posts=Map<Bucket,Offsets>;
impl View for Offsets {
    type V=List;
    closed spec fn view(&self)->List { match self {Offsets::Empty=>seq![], Offsets::Single(i)=>seq![*i],Offsets::Shared(v)=>v@ } }
}
impl View for Index {
    type V=Row;
    closed spec fn view(&self)->Row { self.entries@.items }
}
spec fn offsets(m:Posts,k:Bucket) -> List {
    if m.contains_key(k) {m[k]@} else { Seq::empty() }
}
spec fn appended(m:Posts,z:Posts,key:Bucket,n:usize) -> bool {
    forall |k:Bucket| #[trigger] offsets(z,k) == if k == key { offsets(m,k).push(n) } else { offsets(m,k) }
}
impl Access {
    spec fn class(self,t:&TypeTable)->Option<Property> {
        use Property::*;
        let key=match self.property {
            Selector::Member(_,k) | Selector::Own(_,k) | Selector::Has(k)
            | Selector::Absent(k) | Selector::Reconfigured(k) => Some(k),
            _=>None,
        };
        match key {
            Some(Field(n)) => match crate::array_position(t.spelling(n)) {Some(i)=>Some(Item(i)), None=>Some(Field(n))},
            Some(Item(_) | Symbol(_))=>key,
            _=>None,
        }
    }
}
impl Fact {
    spec fn key(self,t:&TypeTable)->int {
        match self {
            Self::Site(a)=>match a.class(t) {
                Some(Property::Field(n))=>TEXT+STRIDE*n.0,
                Some(Property::Item(i))=>ITEM+STRIDE*i,
                Some(Property::Symbol(n))=>SYMBOL+STRIDE*n.0,
                _=>COMPUTED as int,
            },
            _=>0,
        }
    }
    spec fn posts(self,t:&TypeTable,k:Bucket)->bool {
        let (g,s)=self.lane();
        k.0==g && (k.1==s || k.1==s+self.key(t))
    }
    #[verifier::opaque]
    pub(super) closed spec fn candidate(self,t:&TypeTable,b:Self)->bool {
        match (self,b) {
            (Fact::Publish(i,_),Fact::Consume(j,_)) | (Fact::Consume(j,_),Fact::Publish(i,_))=>i==j,
            (Fact::Site(a),Fact::Site(z))=>a.object==z.object && (a.port is Read)!=(z.port is Read) &&
                (a.class(t) is None || z.class(t) is None || a.class(t)==z.class(t)),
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
spec fn selected(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List) -> bool {
    &&& p.len()<=usize::MAX && sorted(p,x) && sorted(p,y)
    &&& forall |r:usize| #![trigger x.contains(r)] #![trigger y.contains(r)] r<p.len() ==> {
        &&& !(x.contains(r) && y.contains(r))
        &&& (accept(p[r as int]) <==> x.contains(r) || y.contains(r))
    }
}
pub(super) open spec fn arm(f:Fact)->Ty {
    match f { Fact::Publish(_,Datum::Value(v))=>v.ty, _=>Ty::NEVER }
}
impl Index {
    pub(super) open spec fn published(self,i:Slot)->Row {
        self@.filter(|f:Fact|f matches Fact::Publish(j,_) && j==i)
    }
    pub(super) open spec fn alternatives(self,i:Slot,t:&TypeTable)->Set<Ty> {
        t.data.flatten(self.published(i).map_values(|f:Fact|arm(f)))
    }

    pub(super) closed spec fn valid(self,t:&TypeTable)->bool {
        &&& self@.len()<=usize::MAX && self@.no_duplicates() && hash_map_inv(&self.positions)
        &&& forall |k:Bucket| index(t,self@,k,#[trigger] offsets(self.positions@,k))
    }
    pub(super) open spec fn indexed(self)->bool {exists |t:&TypeTable| #[trigger] self.valid(t)}
    pub(super) closed spec fn reads(self)->Row {self.entries@.reads}
    pub(super) closed spec fn probes(self)->nat {self.entries@.offers}
    pub(super) open spec fn recorded(self,z:Self,a:Fact,visited:Option<usize>,q:Agenda,r:Agenda,t:&TypeTable)->bool {
        let fresh=visited is Some;
        let out=if fresh {self@.filter(|b:Fact| a.candidate(t,b))} else {Seq::empty()};
        &&& fresh == !self@.contains(a) && z.valid(t) && z@.len()<=usize::MAX
        &&& z@ == if fresh {self@.push(a)} else {self@}
        &&& transition(t,facts(self@),a,q@,r@)
        &&& if fresh {visited->Some_0==out.len() && r.size()<=q.size()+out.len()+unary(a)} else {r==q}

        &&& z.probes()==self.probes()+1 && z.reads()==self.reads()+out
    }
    pub(super) open spec fn observed(self,z:Self,i:Slot,out:(usize,Option<Fact>))->bool {
        let v=self@.filter(|f:Fact|f matches Fact::Publish(j,_) && j==i);
        &&& z@==self@ && z.indexed() && (forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t))
        &&& out.0==v.len() && out.1==if v.len()==1 {Some(v[0])} else {None}
    }
    proof fn column_order(self,i:Slot,x:List)
        requires self.indexed(),x==offsets(self.positions@,(i.0,0))
        ensures sorted(self@,x), x.map_values(|k:usize|self@[k as int])==self@.filter(|f:Fact|f matches Fact::Publish(r,_) && r==i)
    {
        let t=choose |t:&TypeTable| self.valid(t);
        assert(index(t,self@,(i.0,0),x));
        assert((|f:Fact|f.posts(t,(i.0,0))) =~= (|f:Fact|f matches Fact::Publish(r,_) && r==i));
    }
    proof fn update(self,z:Self,a:Fact,mid:Posts,t:&TypeTable)
        requires self.valid(t),z@==self@.push(a),hash_map_inv(&z.positions),!self@.contains(a),
            appended(self.positions@,mid,a.lane(),self@.len() as usize),
            if a.key(t)==0 {mid==z.positions@} else {
                appended(mid,z.positions@,(a.lane().0,(a.lane().1+a.key(t)) as u64),self@.len() as usize)
            },self@.len()<usize::MAX,
        ensures z.valid(t)
    {
        broadcast use Seq::<_>::lemma_filter_push;
        assert forall |k:Bucket| index(t,z@,k,#[trigger] offsets(z.positions@,k)) by {
            let prev=offsets(self.positions@,k);
            let next=offsets(z.positions@,k);
            assert(index(t,self@,k,prev));
            assert(next == if a.posts(t,k) {prev.push(self@.len() as usize)} else {prev});
            let v=prev.map_values(|i:usize|self@[i as int]);
            assert(next.map_values(|i:usize|z@[i as int]) =~= if a.posts(t,k) {v.push(a)} else {v});
            assert forall |i:usize| i<z@.len() implies (#[trigger] next.contains(i) <==> z@[i as int].posts(t,k)) by {
                if prev.contains(i) { let j=choose |j:int| 0<=j<prev.len() && #[trigger] prev[j]==i; }
            }
        }
    }
    proof fn select(self,a:Fact,x:List,y:List,other:u64,t:&TypeTable)
        requires self.valid(t), other==if a.lane().1==0 || a.lane().1==MEMBERS || a.lane().1==EXPOSED {a.lane().1+1} else {a.lane().1-1},
            x==if a.lane().1==2 {Seq::<usize>::empty()} else {offsets(self.positions@,(a.lane().0,(other + if a.key(t)<=COMPUTED {0} else {a.key(t)}) as u64))},
            y==if a.key(t)<=COMPUTED {Seq::<usize>::empty()} else {offsets(self.positions@,(a.lane().0,(COMPUTED+other) as u64))},
        ensures selected(self@,|b:Fact|a.candidate(t,b),x,y)
    {
        reveal(Fact::candidate);
        let k=(a.lane().0,(other + if a.key(t)<=COMPUTED {0} else {a.key(t)}) as u64);
        if a.lane().1!=2 {assert(index(t,self@,k,x));}
        if a.key(t)>COMPUTED {assert(index(t,self@,(a.lane().0,(COMPUTED+other) as u64),y));}
        assert forall |r:usize| r<self@.len() implies {
            &&& !(#[trigger] x.contains(r) && #[trigger] y.contains(r))
            &&& (#[trigger] a.candidate(t,self@[r as int]) <==> x.contains(r) || y.contains(r))
        } by {
            if a.key(t)<=COMPUTED {assert(!y.contains(r));}
            if a.lane().1==2 {assert(!x.contains(r));}
        }
    }
}
/// A cursor separates earlier offsets from those still to visit.
spec fn cursor(x:List,i:int,n:int)->bool {
    0<=i<=x.len() && (i>0 ==> x[i-1]<n) && (i<x.len() ==> n<=x[i])
}

proof fn gap(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List,i:int,j:int,lo:int,hi:int)
    requires selected(p,accept,x,y),0<=lo<=hi<=p.len(),
        cursor(x,i,lo),cursor(y,j,lo),cursor(x,i,hi),cursor(y,j,hi)
    ensures p.take(hi).filter(accept)==p.take(lo).filter(accept)
    decreases hi
{
    if hi>lo {
        gap(p,accept,x,y,i,j,lo,hi-1);
        let k=(hi-1) as usize;
        if x.contains(k) {let h=x.index_of(k);assert(false);}
        if y.contains(k) {let h=y.index_of(k);assert(false);}
        assert(!accept(p[hi-1]));
        p.lemma_take_succ_push(hi-1);
        p.take(hi-1).lemma_filter_push(p[hi-1],accept);
    }
}
impl Fact {
    pub(super) proof fn covers(self,b:Self,t:&TypeTable,f:Self)
        requires crate::fact::interaction(t,self,b,f),self!=b
        ensures self.candidate(t,b)
    {
        broadcast use crate::adapters::interned;
        reveal(Fact::candidate);
        if let (Fact::Site(a),Fact::Site(r),Fact::Consume(i,crate::fact::Use::Copy(j)))=(self,b,f) {
            assert(a.pair(r,t,i,j));
        }
    }
}
}
