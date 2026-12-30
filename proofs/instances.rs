verus! {
impl Calls {
    pub(super) closed spec fn offset(self,k:(u32,usize))->Option<u32> {
        let (i,j)=k;
        if i>=self.rows@.len() {None} else {
            let (base,n)=self.rows@[i as int];
            if j<n && base+j<=u32::MAX {Some((base+j) as u32)} else {None}
        }
    }
    pub(super) closed spec fn valid(self)->bool {
        &&& self.entries@.len()<=FORMAL
        &&& forall |i:int| 0<=i<self.rows@.len() ==> {
            let (b,n)=#[trigger] self.rows@[i]; b+n<=self.entries@.len()
        }
        &&& forall |i:int,j:int| 0<=i<self.rows@.len() && 0<=j<self.rows@.len() && i!=j ==> {
            let (b,n)=#[trigger] self.rows@[i]; let (c,m)=#[trigger] self.rows@[j];
            n==0 || m==0 || b+n<=c || c+m<=b
        }
    }
    pub(super) open spec fn extends(self,z:Self)->bool {
        forall |k:(u32,usize)| #[trigger] self.offset(k) is Some ==> z.offset(k)==self.offset(k)
    }
    spec fn answer(self,k:(u32,usize))->Option<Edge>{
        match self.offset(k) {Some(n) if n<self.entries@.len()=>self.entries@[n as int],_=>None}
    }
}
impl View for Calls {
    type V=IMap<(u32,usize),Edge>;
    closed spec fn view(&self)->Self::V {
        IMap::new(|k:(u32,usize)|self.answer(k) is Some,|k:(u32,usize)|self.answer(k).unwrap())
    }
}

broadcast use vstd::std_specs::vec::lemma_vec_obeys_view_eq;
use vstd::std_specs::hash::hash_map_inv;
use crate::body::Summary;
type Code=Seq<Summary>;
pub(super) open spec fn calls(b:Summary)->nat {b.calls@.len()}
impl Frames {
    pub(super) open spec fn known(self,c:Code)->bool {
        forall |i:int| 0<=i<self.items@.len() ==> {
            let k=(#[trigger] self.items@[i]).index() as int;
            k<c.len()
        }
    }


    pub(super) open spec fn wired(self,c:Code)->bool {
        &&& self.items@.len()<=u32::MAX && self.known(c) && self.edges.valid()
        &&& forall |s:(u32,usize)| self.edges@.contains_key(s) ==> (#[trigger] self.edges@[s].target).0<self.items@.len()
    }
    #[verifier::inline]
    pub(super) open spec fn graph(self,c:Code)->Graph {
        Graph {items:self.items@,edges:self.edges@,code:c}
    }
    pub(super) open spec fn roots(self)->bool { self.edges@==IMap::empty() && self.homes@==Map::empty() }
    pub(super) open spec fn valid_site(self,c:Code,i:int,j:int)->bool {
        0<=i<self.items@.len() && self.active@[i] && 0<=j<calls(c[self.items@[i].0 as int])
    }
}


pub(super) ghost struct Graph {
    pub(super) items:Seq<TemplateId>,
    pub(super) edges:IMap<(u32,usize),Edge>,
    pub(super) code:Code,
}
impl Graph {
    pub(super) open spec fn site(self,s:(u32,usize))->bool {
        s.0<self.items.len() && s.1<self.code[self.items[s.0 as int].0 as int].calls@.len()
    }
    pub(super) open spec fn covers(self,r:usize,x:spec_fn(u32)->bool)->bool {
        &&& forall |i:u32| i<r ==> #[trigger] x(i)
        &&& forall |s:(u32,usize)| self.site(s) && x(s.0) && #[trigger] self.edges.contains_key(s)
            ==> x(self.edges[s].target.0)
    }
    pub(super) open spec fn necessary(self,r:usize,i:u32)->bool {
        forall |m:spec_fn(u32)->bool| #[trigger] self.covers(r,m) ==> m(i)
    }
    pub(super) open spec fn reachable(self,r:usize,x:Seq<bool>)->bool {
        &&& x.len()==self.items.len()
        &&& self.covers(r,|i:u32|x[i as int])
        &&& forall |i:u32| i<x.len() && #[trigger] x[i as int] ==> self.necessary(r,i)
    }
    pub(super) open spec fn complete(self,x:Seq<bool>)->bool {
        forall |s:(u32,usize)| self.site(s) && x[s.0 as int] ==> #[trigger] self.edges.contains_key(s)
    }
}
pub(super) type Shapes=Seq<FramePlan>;
type Rank=Seq<usize>;
pub(super) type Ports=(crate::TypeHandle,Seq<crate::TypeHandle>);
pub(super) open spec fn handles(xs:Seq<crate::root::RegisterPlan>)->Seq<crate::TypeHandle> {
    xs.map_values(|p:crate::root::RegisterPlan|p.site.storage)
}
impl FramePlan {
    pub(super) open spec fn layout(self)->Ports {
        (self.result.storage,handles(self.registers@))
    }
}
type Partition=(u32,usize);
pub(super) type Label=(u32,Ports,nat);
pub(super) type Viewpoint=spec_fn(Seq<int>)->Option<Label>;
pub(super) open spec fn live<A>(a:Seq<A>,i:int)->bool {0<=i<a.len()}
impl FramePlan {
    pub(super) open spec fn safe(self,n:nat)->bool {
        forall |j:int| 0<=j<self.calls@.len() ==> #[trigger] self.calls@[j]<n
    }
    pub(super) open spec fn observation(self,c:Rank)->Rank {
        self.calls@.map_values(|k:usize|c[k as int])
    }
}
spec fn followers(c:Rank)->Set<int>{
    vstd::set_lib::set_int_range(0,c.len() as int).filter(|i:int| c[i]!=i)
}
pub(super) open spec fn observations(n:nat,at:spec_fn(int)->FramePlan)->crate::law::System<int,int,Option<Label>>{
    crate::law::System {
        see:|i:int| if 0<=i<n {Some((at(i).template.0,at(i).layout(),at(i).calls@.len()))}else{None},
        step:|i:int,j:int| if 0<=i<n && live(at(i).calls@,j) {at(i).calls@[j] as int}else{-1},
    }
}
impl Candidates {
    #[verifier::inline]
    pub(super) open spec fn graph(self)->bool{
        forall |i:int| live(self.items@,i) ==> (#[trigger] self.items@[i]).safe(self.items@.len())
    }
    pub(super) open spec fn group(self,c:Rank,i:int)->Partition { (self.items@[i].template.0,c[i]) }
    pub(super) open spec fn key(self,c:Rank,i:int)->(Partition,(Ports,Rank)){
        (self.group(c,i),(self.items@[i].layout(),self.items@[i].observation(c)))
    }
    pub(super) open spec fn canonical(self,c:Rank)->bool {
        forall |i:int| 0<=i<c.len() ==> {
            let r=#[trigger] c[i] as int;
            0<=r<=i && live(self.items@,r) && c[r]==r
        }
    }
    pub(super) open spec fn refines(self,c:Rank,d:Rank,n:nat)->bool {
        &&& d.len()==n && self.canonical(d)
        &&& forall |i:int,j:int| live(self.items@,i) && live(self.items@,j) && i<n && j<n ==>
            (#[trigger] d[i]==#[trigger] d[j])==(self.key(c,i)==self.key(c,j))
    }
    pub(super) open spec fn catalog(self,c:Rank,d:Rank,m:Map<Partition,crate::engine::postings::Offsets>)->bool {
        forall |p:Partition,i:usize| #![trigger m[p]@.contains(i)] #![trigger self.group(c,i as int),m.contains_key(p)]
        m.contains_key(p) && m[p]@.contains(i) <==>
        i<d.len() && d[i as int]==i && self.group(c,i as int)==p
    }

    pub(super) open spec fn system(self)->crate::law::System<int,int,Option<Label>> {
        observations(self.items@.len(),|i:int|self.items@[i])
    }
    pub(super) open spec fn view_at(self,i:int)->Viewpoint {self.system().view(i)}
    pub(super) open spec fn coarse(self,c:Rank)->bool {
        &&& c.len()==self.items@.len()
        &&& forall |i:int,j:int| live(self.items@,i) && live(self.items@,j) && self.view_at(i)==self.view_at(j) ==>
            #[trigger] c[i]==#[trigger] c[j]
        &&& self.canonical(c)
    }
    pub(super) open spec fn stable(self,c:Rank)->bool {
        &&& self.refines(c,c,self.items@.len())
        &&& self.coarse(c)

    }
}

impl Candidates {
    proof fn distinguish(self,c:Rank,d:Rank)
        requires self.graph(),self.coarse(c),self.refines(c,d,self.items@.len())
        ensures self.coarse(d), c!=d ==> followers(d).len()<followers(c).len()
    {
        assert forall |i:int,j:int| live(self.items@,i) && live(self.items@,j) && self.view_at(i)==self.view_at(j)
            implies #[trigger] d[i]==#[trigger] d[j] by {
            let x=self.items@[i];
            let y=self.items@[j];
            let m=self.system();
            m.congruence(m,i,j,0);
            assert(x.observation(c) =~= y.observation(c)) by {
                assert forall |h:int| live(x.calls@,h) implies
                    c[#[trigger] x.calls@[h] as int]==c[y.calls@[h] as int] by {
                    m.congruence(m,i,j,h);
                }
            }
        }
        if c!=d {
            assert forall |i:int| followers(d).contains(i) implies followers(c).contains(i) by {
                if live(self.items@,i) {assert(d[d[i] as int]==d[i]); assert(c[d[i] as int]==c[i]);}
            }
            assert(exists |i:int| 0<=i<c.len() && #[trigger] c[i]!=d[i]) by {if c =~= d {assert(false);}}
            let i=choose |i:int| 0<=i<c.len() && #[trigger] c[i]!=d[i];
            let j=d[i] as int;
            assert(c[j]==c[i]);
            followers(d).lemma_subset_not_in_lt(followers(c),j);
        }
    }

}
}

verus! {
impl View for Activity {
    type V=Seq<bool>;
    closed spec fn view(&self)->Seq<bool> { self.0@.map_values(|v:Ingress| v !is Dormant) }
}
pub(super) broadcast proof fn activity(a:Activity)
    ensures #[trigger] a@ == a.0@.map_values(|v:Ingress|v !is Dormant)
{}

pub(super) type Links=spec_fn(OriginId)->Option<OriginId>;
impl Frames {
    pub(super) closed spec fn follow_from(edges:Calls,active:Activity,source:Vec<Vec<OriginId>>,x:OriginId)->Option<OriginId> {
        let (actor,k)=x.0;
        if actor<FORMAL {None}
        else if actor<RETURNED {
            let i=actor-FORMAL;
            if i>=active.0@.len() {None} else {
                match active.0@[i] {
                    Ingress::Via(from,site)=>match edges@.get((from.0,site)) {
                        Some(e) if k<e.inputs@.len()=>Some(e.inputs@[k as int]),
                        _=>None,
                    },
                    _=>None,
                }
            }
        } else {
            let h=actor-(if actor>=GLOBAL {GLOBAL}else{RETURNED});
            if h>=edges.entries@.len() {None} else {
                match edges.entries@[h] {
                    Some(e) if e.target.0<source@.len()=>{
                        let row=source@[e.target.0 as int]@;
                        let j=e.inputs@.len()+1+k;
                        if j<row.len() {Some(row[j])} else {None}
                    },
                    _=>None,
                }
            }
        }
    }
    pub(super) open spec fn parent(self,x:OriginId)->Option<OriginId> {Self::follow_from(self.edges,self.active,self.source,x)}
    pub(super) open spec fn parents(self)->Links {
        let c=self.edges;let a=self.active;let s=self.source;|x:OriginId|Self::follow_from(c,a,s,x)
    }
    pub(super) open spec fn owner(self,x:OriginId)->Option<OriginId> {owner(self.parents(),x)}
}
type Answer=Option<(OriginId,nat)>;
spec fn next(a:Answer)->Answer {
    match a {Some((x,n))=>Some((x,n+1)),None=>None}
}
spec fn step(p:Links,x:OriginId,n:nat)->Answer decreases n {
    if !x.forwarded() {Some((x,0))}
    else if n==0 || p(x) is None {None}
    else {next(step(p,p(x).unwrap(),(n-1) as nat))}
}
spec fn stamp(x:OriginId)->int { (x.0.0-FORMAL)*4294967296+x.0.1 }
spec fn resolved(p:Links,n:nat)->Set<int>{
    vstd::set_lib::set_int_range(0,u64::MAX as int).filter(|i:int|
        exists |x:OriginId| x.forwarded() && #[trigger] stamp(x)==i && step(p,x,n) is Some)
}
proof fn stable(p:Links,n:nat,x:OriginId)
    ensures step(p,x,n) is Some ==> step(p,x,n+1)==step(p,x,n) && step(p,x,n).unwrap().1<=n
    decreases n
{
    if n>0 && x.forwarded() && p(x) is Some {stable(p,(n-1) as nat,p(x).unwrap());}
}
proof fn gain(p:Links,n:nat,x:OriginId)
    requires step(p,x,n)!=step(p,x,n+1)
    ensures resolved(p,n+1).len()>n
    decreases n
{
    stable(p,n,x);
    let i=stamp(x);
    let a=resolved(p,n);
    let b=resolved(p,n+1);
    assert(x.forwarded() && p(x) is Some);
    if n>0 {gain(p,(n-1) as nat,p(x).unwrap());}
    assert(!a.contains(i)) by {
        if a.contains(i) {
            let y=choose |y:OriginId| y.forwarded() && #[trigger] stamp(y)==i && step(p,y,n) is Some;
            assert(x==y);
        }
    }
    assert(0<=i<u64::MAX);
    assert(step(p,x,n+1) is Some);
    assert(b.contains(i));
    assert(a.insert(i)<=b) by {
        assert forall |j:int| a.contains(j) implies b.contains(j) by {
            let y=choose |y:OriginId| y.forwarded() && #[trigger] stamp(y)==j && step(p,y,n) is Some;
            stable(p,n,y);
        }
    }
    vstd::set_lib::lemma_len_subset(a.insert(i),b);
}
pub(super) closed spec fn owner(p:Links,x:OriginId)->Option<OriginId> {
    match step(p,x,u64::MAX as nat) {Some((v,_))=>Some(v),_=>None}
}
proof fn relay(p:Links,x:OriginId)
    requires x.forwarded()
    ensures step(p,x,u64::MAX as nat)==if p(x) is Some {next(step(p,p(x).unwrap(),u64::MAX as nat))}else{None},
        p(x) is Some ==> owner(p,x)==owner(p,p(x).unwrap())
{
    let n=u64::MAX as nat;
    if step(p,x,n)!=step(p,x,n+1) {
        gain(p,n,x);
        vstd::set_lib::lemma_int_range(0,n as int);
        let all=vstd::set_lib::set_int_range(0,n as int);
        assert(resolved(p,n+1)<=all);
        vstd::set_lib::lemma_len_subset(resolved(p,n+1),all);
    }
}
}

verus! {
type Site=(u32,usize);
impl Frames {
    pub(super) closed spec fn routed(self)->bool {
        let c=self.edges;
        &&& forall |s:Site,t:Site| #[trigger] c.offset(s) is Some && c.offset(s)==#[trigger] c.offset(t) ==> s==t
        &&& forall |s:Site,i:u32,b:bool| c@.contains_key(s) ==> {
            let e=c@[s];
            let j=e.inputs@.len()+1+i;
            let x=#[trigger] OriginId::returned(c.offset(s).unwrap(),i,b);
            let k=e.target.0 as int;
            &&& c.offset(s) is Some && c.offset(s).unwrap()<FORMAL
            &&& k<self.source@.len() && j<self.source@[k]@.len() ==> {
                let v=self.source@[k]@[j];
                self.parent(x)==Some(v) && self.owner(x)==self.owner(v)
            }
        }
        &&& forall |a:InstanceId,i:u32| a.0<FORMAL && a.0<self.active.0@.len() ==> {
            let x=#[trigger] OriginId::input(a,i);
            match self.active.0@[a.0 as int] {
                Ingress::Via(o,j)=>match c@.get((o.0,j)) {
                    Some(e) if i<e.inputs@.len()=>self.parent(x)==Some(e.inputs@[i as int]) && self.owner(x)==self.owner(e.inputs@[i as int]),
                    _=>true,
                },
                _=>true,
            }
        }
    }
    pub(super) proof fn certify(self)
        requires self.edges.valid()
        ensures self.routed()
    {
        assert forall |x:OriginId| x.forwarded() && #[trigger] self.parent(x) is Some implies
            self.owner(x)==self.owner(self.parent(x).unwrap()) by { relay(self.parents(),x); }
    }
}
}
