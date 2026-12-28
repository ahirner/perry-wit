use vstd::std_specs::hash::hash_map_inv;
verus! {
impl Access {
    spec fn key(self)->Option<Property> {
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
    pub(super) closed spec fn candidate(self,t:&TypeTable,b:Self) -> bool {
        (self.port is Read) != (b.port is Read) &&
            (self.start(t)==2 || b.start(t)==2 || self.start(t)==b.start(t))
    }
}

type Row = Seq<Access>;
type List = Seq<usize>;
type Positions = Map<u64,Vec<usize>>;
impl View for AccessLog {
    type V = Row;
    closed spec fn view(&self)-> Row { self.entries@.items }
}
spec fn offsets(m:Positions,k:u64) -> List {
    if m.contains_key(k) {m[k]@} else { Seq::empty() }
}
spec fn appended(m:Positions,z:Positions,key:u64,n:usize) -> bool {
    forall |k:u64| #[trigger] offsets(z,k) == if k == key { offsets(m,k).push(n) } else { offsets(m,k) }
}
impl Access {
    spec fn lane(self) -> int { if self.port is Read {0} else {1} }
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
    spec fn posts(self,t:&TypeTable,k:u64) -> bool { k==self.lane() || k==self.lane()+self.start(t) }
}
spec fn sorted(p:Row,x:List) -> bool {
    &&& forall |i:int| 0<=i<x.len() ==> #[trigger] x[i]<p.len()
    &&& forall |i:int,j:int| 0<=i<j<x.len() ==> #[trigger] x[i] < #[trigger] x[j]
}
spec fn index(t:&TypeTable,p:Row,k:u64,x:List) -> bool {
    &&& sorted(p,x)
    &&& forall |i:usize| i < p.len() ==> (#[trigger] x.contains(i) <==> p[i as int].posts(t,k))
}
spec fn selected(t:&TypeTable,p:Row,a:Access,x:List,y:List) -> bool {
    &&& p.len()<=usize::MAX && sorted(p,x) && sorted(p,y)
    &&& forall |r:usize| #![trigger x.contains(r)] #![trigger y.contains(r)] r<p.len() ==> {
        &&& !(x.contains(r) && y.contains(r))
        &&& (a.candidate(t,p[r as int]) <==> x.contains(r) || y.contains(r))
    }
}
spec fn pairs(t:&TypeTable,v:Row)->nat decreases v.len() {
    if v.len()==0 {0} else {let p=v.drop_last(); pairs(t,p)+p.filter(|b:Access|v.last().candidate(t,b)).len()}
}
impl AccessLog {
    pub(super) closed spec fn valid(self,t:&TypeTable)->bool {
        hash_map_inv(&self.positions) && forall |k:u64| index(t,self@,k,#[trigger] offsets(self.positions@,k))
    }
    pub(super) closed spec fn reads(self) -> nat { self.entries@.reads }
    pub(super) closed spec fn probes(self) -> nat { self.entries@.offers }
    pub(super) closed spec fn matches(self,t:&TypeTable) -> nat { pairs(t,self@) }
    pub(super) open spec fn recorded(self,z:Self,a:Access,fresh:bool,out:Row,t:&TypeTable) -> bool {
        &&& fresh == !self@.contains(a) && z.valid(t) && z@.len()<=usize::MAX
        &&& z@ == if fresh {self@.push(a)} else {self@}
        &&& out == if fresh {self@.filter(|b:Access| a.candidate(t,b))} else {Seq::empty()}
        &&& forall |b:Access| #[trigger] out.contains(b) ==> a.plausible(b)
        &&& z.probes()==self.probes()+1 && z.matches(t)==self.matches(t)+out.len()
        &&& crate::work() ==> z.reads()==self.reads()+out.len()
    }
    proof fn update(self,z:Self,a:Access,mid:Positions,t:&TypeTable)
        requires self.valid(t),z@==self@.push(a),hash_map_inv(&z.positions),
            appended(self.positions@,mid,a.lane() as u64,self@.len() as usize),
            appended(mid,z.positions@,(a.lane()+a.start(t)) as u64,self@.len() as usize),self@.len()<usize::MAX,
        ensures z.valid(t)
    {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        assert forall |k:u64| index(t,z@,k,#[trigger] offsets(z.positions@,k)) by {
            let prev=offsets(self.positions@,k);
            let next=offsets(z.positions@,k);
            assert(index(t,self@,k,prev));
            assert(next == if a.posts(t,k) {prev.push(self@.len() as usize)} else {prev});
            assert forall |i:usize| i<z@.len() implies (#[trigger] next.contains(i) <==> z@[i as int].posts(t,k)) by {
                if prev.contains(i) { let j=choose |j:int| 0<=j<prev.len() && #[trigger] prev[j]==i; }
            }
        }
    }
    proof fn select(self,a:Access,x:List,y:List,t:&TypeTable)
        requires self.valid(t),self@.len()<=usize::MAX,
            x==offsets(self.positions@,(1-a.lane() + if a.start(t)==2 {0} else {a.start(t)}) as u64),
            y==if a.start(t)==2 {Seq::<usize>::empty()} else {offsets(self.positions@,(3-a.lane()) as u64)},
        ensures selected(t,self@,a,x,y)
    {
        let k=(1-a.lane() + if a.start(t)==2 {0} else {a.start(t)}) as u64;
        assert(index(t,self@,k,x));
        if a.start(t)!=2 {assert(index(t,self@,(3-a.lane()) as u64,y));}
        assert forall |r:usize| r<self@.len() implies {
            &&& !(#[trigger] x.contains(r) && #[trigger] y.contains(r))
            &&& (#[trigger] a.candidate(t,self@[r as int]) <==> x.contains(r) || y.contains(r))
        } by {
            let b=self@[r as int];
            if a.start(t)==2 { assert(!y.contains(r)); }
            assert(b.start(t)>=2);
        }
    }
}

spec fn past(x:List,i:int)->int { if i==0 {0} else {x[i-1]+1} }
spec fn cut(x:List,y:List,i:int,j:int)->int { vstd::math::max(past(x,i),past(y,j)) }
spec fn progress(t:&TypeTable,p:Row,a:Access,x:List,y:List,i:int,j:int,out:Row)->bool {
    let n=cut(x,y,i,j);
    &&& selected(t,p,a,x,y) && 0<=i<=x.len() && 0<=j<=y.len()
    &&& 0<=n<=p.len() && (i<x.len() ==> n<=x[i]) && (j<y.len() ==> n<=y[j])
    &&& out==p.take(n).filter(|b:Access| a.candidate(t,b))
}
proof fn skip(t:&TypeTable,p:Row,a:Access,x:List,y:List,i:int,j:int,out:Row,h:int)
    requires progress(t,p,a,x,y,i,j,out), cut(x,y,i,j)<=h<=p.len(),
        i<x.len() ==> h<=x[i], j<y.len() ==> h<=y[j],
    ensures out==p.take(h).filter(|b:Access| a.candidate(t,b)),
    decreases h
{
    if h>cut(x,y,i,j) {
        skip(t,p,a,x,y,i,j,out,h-1);
        let r=(h-1) as usize;
        if x.contains(r) { let k=choose |k:int| 0<=k<x.len() && #[trigger] x[k]==r; assert(false); }
        if y.contains(r) { let k=choose |k:int| 0<=k<y.len() && #[trigger] y[k]==r; assert(false); }
        assert(!a.candidate(t,p[h-1]));
        assert(p.take(h).drop_last() =~= p.take(h-1));
        reveal(Seq::filter);
    }
}
proof fn advance(t:&TypeTable,p:Row,a:Access,x:List,y:List,i:int,j:int,out:Row,at:usize)
    requires progress(t,p,a,x,y,i,j,out), i<x.len() || j<y.len(),
        at == if j==y.len() || (i<x.len() && x[i]<y[j]) {x[i]} else {y[j]},
    ensures at<p.len(), progress(t,p,a,x,y,
        if j==y.len() || (i<x.len() && x[i]<y[j]) {i+1} else {i},
        if j==y.len() || (i<x.len() && x[i]<y[j]) {j} else {j+1}, out.push(p[at as int]))
{
    if i<x.len() { assert(x.contains(x[i])); }
    if j<y.len() { assert(y.contains(y[j])); }
    skip(t,p,a,x,y,i,j,out,at as int);
    assert(x.contains(at) || y.contains(at));
    assert(a.candidate(t,p[at as int]));
    assert(p.take(at+1).drop_last() =~= p.take(at as int));
    reveal(Seq::filter);
    assert(p.take(at+1).filter(|b:Access| a.candidate(t,b)) == out.push(p[at as int]));
}
proof fn finish(t:&TypeTable,p:Row,a:Access,x:List,y:List,out:Row)
    requires progress(t,p,a,x,y,x.len() as int,y.len() as int,out)
    ensures out==p.filter(|b:Access| a.candidate(t,b)),forall |b:Access| #[trigger] out.contains(b) ==> a.plausible(b)
{
    skip(t,p,a,x,y,x.len() as int,y.len() as int,out,p.len() as int);
    assert(p.take(p.len() as int) =~=p);
    assert forall |b:Access| #[trigger] out.contains(b) implies a.plausible(b) by {
        p.lemma_filter_contains_rev(|x:Access|a.candidate(t,x),b);
    }
}
}
verus! {
impl Access {
    pub(super) proof fn covers_pair(self,b:Self,t:&TypeTable,s:crate::InventoryId,d:crate::InventoryId)
        requires self.pair(b,t,s,d)
        ensures self.candidate(t,b)
    {
        broadcast use crate::adapters::interned;
    }
}
}
