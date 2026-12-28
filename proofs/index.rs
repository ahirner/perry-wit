use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::fact::{interaction,image,covers,transition,Facts,facts};
broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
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
impl Access {
    pub(super) open spec fn key(self)->Option<Property> {
        match self.property {
            Selector::Member(_,k) | Selector::Own(_,k) | Selector::Has(k)
            | Selector::Absent(k) | Selector::Reconfigured(k) => Some(k),
            _=>None,
        }
    }
    pub(super) closed spec fn plausible(self,b:Self)->bool {
        use Property::*;
        match (self.key(),b.key()) {
            (Some(Item(i)), Some(Item(j)))=>i==j,
            (Some(Symbol(i)), Some(Symbol(j)))=>i==j,
            (Some(Symbol(_)), Some(Field(_) | Item(_))) | (Some(Field(_) | Item(_)), Some(Symbol(_)))=>false,
            _=>true,
        }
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
    spec fn start(self,t:&TypeTable) -> int {
        match self.key() {
            Some(Property::Field(n)) => match crate::array_position(t.spelling(n)) {
                None=>TEXT+2*n.0, Some(i)=>ITEM+2*i,
            },
            Some(Property::Item(i))=>ITEM+2*i,
            Some(Property::Symbol(n))=>SYMBOL+2*n.0,
            _=>2,
        }
    }
}
impl Fact {
    spec fn group(self)->(u32,u32) {
        match self {
            Fact::Site(a)=>match a.object { Object::Local(id)=>id.0,Object::Exposed=>(0,0) },
            Fact::Publish(i,_)|Fact::Consume(i,_)|Fact::Declare(i,..)=>i.0,
        }
    }
    spec fn key(self,t:&TypeTable)->int { match self {Fact::Site(a)=>a.start(t),_=>0} }
    spec fn lane(self)->int {
        match self {
            Fact::Publish(..)=>0,Fact::Consume(..)=>1,Fact::Declare(..)=>2,
            Fact::Site(a)=>(if a.object is Local {MEMBERS as int}else{EXPOSED as int})+if a.port is Read {0int}else{1int},
        }
    }
    spec fn opposite(self)->int {
        let s=self.lane();
        if s==0 || s==MEMBERS || s==EXPOSED {s+1} else {s-1}
    }
    spec fn posts(self,t:&TypeTable,k:Bucket)->bool {
        k.0==self.group() && (k.1==self.lane() || k.1==self.lane()+STRIDE*self.key(t))
    }
    pub(super) closed spec fn candidate(self,t:&TypeTable,b:Self)->bool {
        match (self,b) {
            (Fact::Publish(i,_),Fact::Consume(j,_)) | (Fact::Consume(j,_),Fact::Publish(i,_))=>i==j,
            (Fact::Site(a),Fact::Site(z))=>a.plausible(z) && a.object==z.object && (a.port is Read)!=(z.port is Read) &&
                (a.start(t)==2 || z.start(t)==2 || a.start(t)==z.start(t)),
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
    &&& forall |i:usize| i < p.len() ==> (#[trigger] x.contains(i) <==> p[i as int].posts(t,k))
}
spec fn selected(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List) -> bool {
    &&& p.len()<=usize::MAX && sorted(p,x) && sorted(p,y)
    &&& forall |r:usize| #![trigger x.contains(r)] #![trigger y.contains(r)] r<p.len() ==> {
        &&& !(x.contains(r) && y.contains(r))
        &&& (accept(p[r as int]) <==> x.contains(r) || y.contains(r))
    }
}
impl Index {
    pub(super) closed spec fn valid(self,t:&TypeTable)->bool {
        &&& self@.len()<=usize::MAX && self@.no_duplicates() && hash_map_inv(&self.positions)
        &&& forall |k:Bucket| index(t,self@,k,#[trigger] offsets(self.positions@,k))
    }
    pub(super) closed spec fn indexed(self)->bool {exists |t:&TypeTable| #[trigger] self.valid(t)}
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
    proof fn column_order(self,i:Slot,x:List,j:int)
        requires self.indexed(),x==offsets(self.positions@,(i.0,0)),0<=j<=x.len()
        ensures sorted(self@,x),{
            let v=x.map_values(|k:usize|self@[k as int]);
            let p=|f:Fact|f matches Fact::Publish(r,_) && r==i;
            progress(self@,p,x,seq![],j,0,v.take(j)) && (j==x.len() ==> v==self@.filter(p))
        },
        decreases j
    {
        let t=choose |t:&TypeTable| self.valid(t);
        let y=Seq::empty();
        assert(index(t,self@,(i.0,0),x));
        let p=|f:Fact|f matches Fact::Publish(r,_) && r==i;
        let v=x.map_values(|k:usize|self@[k as int]);
        if j==0 {
            assert(selected(self@,p,x,y));reveal(Seq::filter);
            assert(self@.take(0) =~= seq![]);assert(v.take(0) =~= seq![]);
        } else {
            self.column_order(i,x,j-1);
            advance(self@,p,x,y,j-1,0,v.take(j-1),x[j-1]);
            assert(v.take(j) =~= v.take(j-1).push(self@[x[j-1] as int]));
        }
        assert(progress(self@,p,x,y,j,0,v.take(j)));
        if j==x.len() {assert(v.take(j) =~= v);finish(self@,p,x,y,v);}
    }
    proof fn update(self,z:Self,a:Fact,mid:Posts,t:&TypeTable)
        requires self.valid(t),z@==self@.push(a),hash_map_inv(&z.positions),!self@.contains(a),
            appended(self.positions@,mid,(a.group(),a.lane() as u64),self@.len() as usize),
            if a.key(t)==0 {mid==z.positions@} else {
                appended(mid,z.positions@,(a.group(),(a.lane()+STRIDE*a.key(t)) as u64),self@.len() as usize)
            },self@.len()<usize::MAX,
        ensures z.valid(t)
    {
        assert forall |k:Bucket| index(t,z@,k,#[trigger] offsets(z.positions@,k)) by {
            let prev=offsets(self.positions@,k);
            let next=offsets(z.positions@,k);
            assert(index(t,self@,k,prev));
            assert(next == if a.posts(t,k) {prev.push(self@.len() as usize)} else {prev});
            assert forall |i:usize| i<z@.len() implies (#[trigger] next.contains(i) <==> z@[i as int].posts(t,k)) by {
                if prev.contains(i) { let j=choose |j:int| 0<=j<prev.len() && #[trigger] prev[j]==i; }
            }
        }
    }
    proof fn select(self,a:Fact,x:List,y:List,t:&TypeTable)
        requires self.valid(t),
            x==if a.lane()==2 {Seq::<usize>::empty()} else {offsets(self.positions@,(a.group(),(a.opposite() + if a.key(t)<=2 {0} else {STRIDE*a.key(t)}) as u64))},
            y==if a.key(t)<=2 {Seq::<usize>::empty()} else {offsets(self.positions@,(a.group(),(2*STRIDE+a.opposite()) as u64))},
        ensures selected(self@,|b:Fact|a.candidate(t,b),x,y)
    {
        let k=(a.group(),(a.opposite() + if a.key(t)<=2 {0} else {STRIDE*a.key(t)}) as u64);
        if a.lane()!=2 {assert(index(t,self@,k,x));}
        if a.key(t)>2 {assert(index(t,self@,(a.group(),(2*STRIDE+a.opposite()) as u64),y));}
        assert forall |r:usize| r<self@.len() implies {
            &&& !(#[trigger] x.contains(r) && #[trigger] y.contains(r))
            &&& (#[trigger] a.candidate(t,self@[r as int]) <==> x.contains(r) || y.contains(r))
        } by {
            if a.key(t)<=2 {assert(!y.contains(r));}
            if a.lane()==2 {assert(!x.contains(r));}
        }
    }
}
spec fn past(x:List,i:int)->int { if i==0 {0} else {x[i-1]+1} }
spec fn cut(x:List,y:List,i:int,j:int)->int { vstd::math::max(past(x,i),past(y,j)) }
spec fn progress(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List,i:int,j:int,out:Row)->bool {
    let n=cut(x,y,i,j);
    &&& selected(p,accept,x,y) && 0<=i<=x.len() && 0<=j<=y.len()
    &&& 0<=n<=p.len() && (i<x.len() ==> n<=x[i]) && (j<y.len() ==> n<=y[j])
    &&& out==p.take(n).filter(accept)
}
proof fn skip(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List,i:int,j:int,out:Row,h:int)
    requires progress(p,accept,x,y,i,j,out), cut(x,y,i,j)<=h<=p.len(),
        i<x.len() ==> h<=x[i], j<y.len() ==> h<=y[j],
    ensures out==p.take(h).filter(accept),
    decreases h
{
    if h>cut(x,y,i,j) {
        skip(p,accept,x,y,i,j,out,h-1);
        let r=(h-1) as usize;
        if x.contains(r) { let k=choose |k:int| 0<=k<x.len() && #[trigger] x[k]==r; assert(false); }
        if y.contains(r) { let k=choose |k:int| 0<=k<y.len() && #[trigger] y[k]==r; assert(false); }
        assert(!accept(p[h-1]));
        assert(p.take(h).drop_last() =~= p.take(h-1));
        reveal(Seq::filter);
    }
}
proof fn advance(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List,i:int,j:int,out:Row,at:usize)
    requires progress(p,accept,x,y,i,j,out), i<x.len() || j<y.len(),
        at == if j==y.len() || (i<x.len() && x[i]<y[j]) {x[i]} else {y[j]},
    ensures at<p.len(), progress(p,accept,x,y,
        if j==y.len() || (i<x.len() && x[i]<y[j]) {i+1} else {i},
        if j==y.len() || (i<x.len() && x[i]<y[j]) {j} else {j+1}, out.push(p[at as int]))
{
    if i<x.len() { assert(x.contains(x[i])); }
    if j<y.len() { assert(y.contains(y[j])); }
    skip(p,accept,x,y,i,j,out,at as int);
    assert(x.contains(at) || y.contains(at));
    assert(accept(p[at as int]));
    assert(p.take(at+1).drop_last() =~= p.take(at as int));
    reveal(Seq::filter);
    assert(p.take(at+1).filter(accept) == out.push(p[at as int]));
}
proof fn finish(p:Row,accept:spec_fn(Fact)->bool,x:List,y:List,out:Row)
    requires progress(p,accept,x,y,x.len() as int,y.len() as int,out)
    ensures out==p.filter(accept)
{
    skip(p,accept,x,y,x.len() as int,y.len() as int,out,p.len() as int);
    assert(p.take(p.len() as int) =~=p);
}
impl Fact {
    pub(super) proof fn covers(self,b:Self,t:&TypeTable,f:Self)
        requires crate::fact::interaction(t,self,b,f),self!=b
        ensures self.candidate(t,b)
    {
        broadcast use crate::adapters::interned;
        if let (Fact::Site(a),Fact::Site(r),Fact::Consume(i,crate::fact::Use::Copy(j)))=(self,b,f) {
            assert(a.pair(r,t,i,j));
        }
    }
}
}
