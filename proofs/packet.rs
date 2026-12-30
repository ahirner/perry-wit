verus! {
use vstd::std_specs::hash::hash_map_inv;
impl View for PortId {type V=Self;open spec fn view(&self)->Self{*self}}
impl View for Payload {type V=Self;open spec fn view(&self)->Self{*self}}
impl Names {
    pub closed spec fn valid(self)->bool {
        &&& hash_map_inv(&self.ids)
        &&& forall |k:int| 0<=k<self.objects@.len() ==> {
            let o=#[trigger] self.objects@[k];
            !singleton(o) && self.ids@.contains_key(o.0) && self.ids@[o.0]==k
        }
        &&& forall |i:(u32,u32)| self.ids@.contains_key(i) ==> {
            let k=#[trigger] self.ids@[i];
            k<self.objects@.len() && self.objects@[k as int]==OriginId(i)
        }
    }
}

use crate::{index::history, transfer::listeners};
type Objects=Seq<OriginId>;
type Log=Seq<Fact>;
pub(super) type Batch=Seq<(PortId,Payload)>;
type Entries=Seq<(PortId,Datum)>;
pub(super) open spec fn stamp(b:Batch)->Seq<Word>{b.map_values(|e:(PortId,Payload)|e.0.word(e.1))}
proof fn separate(a:(PortId,Payload),b:(PortId,Payload))
    requires a.0.word(a.1)==b.0.word(b.1)
    ensures a==b
{}

broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
impl Payload {
    spec fn legal(self,n:nat)->bool {
        match self { Self::Plain(d)=>d.object() matches Some(o) ==> singleton(o),Self::Reference(_,i)=>i<n }
    }
    spec fn read(self,x:Objects)->Datum {
        match self {
            Self::Plain(d)=>d,
            Self::Reference(ty,i)=>Datum::Value(crate::Value{ty,origin:Provenance::Object(x[i as int])}),
        }
    }
}
spec fn covered(b:Batch,n:nat)->bool {
    forall |i:int| 0<=i<b.len() ==> (#[trigger] b[i]).1.legal(n)
}
spec fn values(b:Batch,x:Objects)->Entries {
    b.map_values(|e:(PortId,Payload)|(e.0,e.1.read(x)))
}
spec fn datum(f:Fact)->Datum{match f {Fact::Publish(_,x)=>x,_=>arbitrary()}}
spec fn loads(p:PortId,r:Log)->Entries {
    r.map_values(|f:Fact|(p,datum(f)))
}

/// Module and boundary allocations are stable across activations and call bindings.
pub(super) open spec fn singleton(o:OriginId)->bool {(o.0.0==0 && o.0.1<u32::MAX) || o.0.0==u32::MAX-1 ||
    o.0.0<u32::MAX-2 && crate::relation::INPUT_BASE<=o.0.1<crate::relation::INPUT_BASE+crate::relation::LOCAL_LIMIT}
spec fn transport(s:Entries,n:Names,x:Objects)->Entries {
    s.map_values(|e:(PortId,Datum)| (e.0, match e.1.object() {
        Some(id) if singleton(id)=>e.1,
        Some(id)=>e.1.on(x[n.ids@[id.0] as int]),
        None=>e.1,
    }))
}
type Roots=Seq<(u32,Slot)>;
pub(super) open spec fn returns(a:Roots)->bool {
    forall |i:int| 0<=i<a.len() ==> (#[trigger] a[i]).0<3
}
struct Query {data:Entries,reads:ISet<Node>}
impl Query {
    spec fn watch(self,n:Node)->Self { Self{reads:self.reads.insert(n),..self} }
    spec fn column(self,h:Log,p:PortId,k:Slot)->Self {
        let n=Node::Slot(k);
        Self {data:self.data+loads(p,history(h,n)),..self.watch(n)}
    }
    spec fn args(h:Log,r:Roots)->Self {
        Self {
            data:r.flat_map(|a:(u32,Slot)|loads(PortId::Register(a.0),history(h,Node::Slot(a.1)))),
            reads:r.map_values(|a:(u32,Slot)|Node::Slot(a.1)).to_iset(),
        }
    }
    spec fn fields(self,h:Log,i:usize,m:usize,w:Log)->Self decreases w.len() {
        if w.len()==0 {self} else {
            let prev=self.fields(h,i,m,w.drop_last());
            match w.last() {
                Fact::Site(a) if a.port is Write && (i>=m || a.at().0.0!=u32::MAX-1)
                    =>prev.column(h,PortId::Field(i,a.property,a.destination()),a.at()),
                _=>prev,
            }
        }
    }
    spec fn scan(self,h:Log,x:Objects,m:usize)->Self decreases x.len() {
        if x.len()==0 {self} else {
            let n=Node::Object(Object::Local(x.last()));
            self.scan(h,x.drop_last(),m).watch(n).fields(h,(x.len()-1) as usize,m,history(h,n))
        }
    }
    spec fn records(self,a:Transfer,b:Transfer,r:Reader,seed:Names,x:Names,out:Interface,args:Roots)->bool {
        &&& self.tracks(a,b,r)
        &&& seed.objects@.is_prefix_of(x.objects@) && out.fits(returns(args),x.objects@.len())
        &&& introduced(out.0@,seed.objects@.len(),x.objects@.len())
        &&& x.valid() && values(out.0@,x.objects@)==self.data
    }
    spec fn tracks(self,t:Transfer,z:Transfer,r:Reader)->bool {
        &&& t.steady(z) && t.ready==z.ready
        &&& forall |k:Node,s:Reader| #[trigger] z.watchers().contains((k,s)) ==
            (t.watchers().contains((k,s)) || s==r && self.reads.contains(k))
    }
    spec fn capture(t:Transfer,x:Names,a:Roots,m:usize)->Self {
        Self::args(t.history(),a).scan(t.history(),x.objects@,m)
    }
}
impl PortId {
    spec fn parent(self,base:nat) -> Option<usize> {
        match self { Self::Register(_) => None, Self::Field(i,..) => if i<base {None} else {Some(i)} }
    }
}

spec fn introduced(b:Batch,base:nat,n:nat)->bool {
    forall |i:usize,z:Batch| base<=i<n && b.is_prefix_of(z) ==> #[trigger] crate::law::reachable(edges(z,base),i)
}
spec fn edges(b:Batch,base:nat) -> crate::law::Rule<usize> {
    |i:usize, from:Option<usize>| exists |j:int| 0<=j<b.len() && {
        let (port,x)=#[trigger] b[j];
        port.parent(base)==from && (x matches Payload::Reference(_,k) && k==i)
    }
}
impl Interface {
    /// Every new identity has a finite path from a root or a previously named object.
    pub(super) closed spec fn rooted(self,base:nat,x:Objects)->bool {
        forall |i:usize| base<=i<x.len() ==> !singleton(x[i as int]) &&
            #[trigger] crate::law::reachable(edges(self.0@,base),i)
    }

    pub(super) open spec fn observed(self,t:Transfer,z:Transfer,x:Names,a:Roots,m:usize,r:Reader)->bool {
        &&& t.steady(z) && t.ready==z.ready
        &&& owned(t,z,r) && Self::dependencies(t,z,x,a,m,r)
        &&& x.valid() && self.fits(returns(a),x.objects@.len())
        &&& self.captures(z,x,a,m,r)
    }
    pub(super) closed spec fn dependencies(t:Transfer,z:Transfer,x:Names,a:Roots,m:usize,r:Reader)->bool {
        Query::capture(t,x,a,m).tracks(t,z,r)
    }
    pub(super) proof fn still(self,t:Transfer,z:Transfer,x:Names,a:Roots,m:usize,r:Reader)
        requires self.captures(t,x,a,m,r),t.history()==z.history(),t.watchers()<=z.watchers()
        ensures self.captures(z,x,a,m,r)
    {}
    pub(super) closed spec fn captures(self,t:Transfer,x:Names,a:Roots,m:usize,r:Reader)->bool {
        let q=Query::capture(t,x,a,m);
        &&& x.valid() && covered(self.0@,x.objects@.len()) && values(self.0@,x.objects@)==q.data
        &&& forall |k:Node| q.reads.contains(k) ==> #[trigger] listeners(t.readers@).contains((k,r))
        &&& forall |i:InstanceId,e:Return,y:Objects,s:Store,f:Facts,g:Facts|
            y.len()>=x.objects@.len() && #[trigger] self.sent(i,e,y,s,f,g) ==>
                Target{frame:i,exits:e,x:y}.produces(transport(q.data,x,y),s.atoms@,f,g)
    }
}
}

verus! {
use crate::{fact::Facts,law::generated};
type Atoms=Map<Atom,u32>;
spec fn indexed(m:Atoms)->bool {
    &&& forall |i:Atom| m.contains_key(i) ==> #[trigger] m[i]<m.len()
    &&& forall |i:Atom,j:Atom| m.contains_key(i) && m.contains_key(j) && #[trigger] m[i]==#[trigger] m[j] ==> i==j
}
pub(super) open spec fn step(p:Objects,x:OriginId,n:nat)->Option<OriginId>
    decreases n
{
    if !x.forwarded() {Some(x)}
    else if n==0 || x.0.1>=p.len() {None}
    else {step(p,p[x.0.1 as int],(n-1) as nat)}
}
spec fn resolved(p:Objects,n:nat)->Set<int>{
    vstd::set_lib::set_int_range(0,p.len() as int).filter(|i:int|n>0 && step(p,p[i],(n-1) as nat).is_some())
}
proof fn stable(p:Objects,n:nat,x:OriginId)
    ensures step(p,x,n) is Some ==> step(p,x,n+1)==step(p,x,n)
    decreases n
{
    if n>0 && x.forwarded() && x.0.1<p.len(){stable(p,(n-1) as nat,p[x.0.1 as int]);}
}
proof fn gain(p:Objects,n:nat,x:OriginId)
    requires step(p,x,n)!=step(p,x,n+1)
    ensures resolved(p,n+1).len()>n
    decreases n
{
    stable(p,n,x);
    let i=x.0.1 as int;
    let a=resolved(p,n);
    let b=resolved(p,n+1);
    assert(x.forwarded() && i<p.len());
    if n>0 {gain(p,(n-1) as nat,p[i]);}
    assert(!a.contains(i));
    assert(a.insert(i)<=b) by {
        assert forall |j:int| a.insert(i).contains(j) implies b.contains(j) by {
            if j!=i {stable(p,(n-1) as nat,p[j]);}
        }
    }
    vstd::set_lib::lemma_len_subset(a.insert(i),b);
}
pub(super) open spec fn owner(p:Objects,x:OriginId)->Option<OriginId> {step(p,x,p.len())}
pub(super) proof fn relay(p:Objects,x:OriginId)
    requires x.forwarded(),x.0.1<p.len()
    ensures owner(p,x)==owner(p,p[x.0.1 as int])
{
    let n=p.len();
    let all=vstd::set_lib::set_int_range(0,n as int);
    if step(p,x,n)!=step(p,x,n+1) {
        gain(p,n,x);
        vstd::set_lib::lemma_int_range(0,n as int);
        assert(resolved(p,n+1)<=all);
        vstd::set_lib::lemma_len_subset(resolved(p,n+1),all);
    }
}
pub(super) open spec fn closed(p:Objects)->bool {
    forall |i:int| 0<=i<p.len() ==> !(#[trigger] p[i]).forwarded() || p[i].0.1<p.len()
}
proof fn more_names(p:Objects,q:Objects,x:OriginId,k:nat)
    requires closed(p),p.is_prefix_of(q),!x.forwarded() || x.0.1<p.len()
    ensures step(p,x,k)==step(q,x,k)
    decreases k
{
    if k>0 && x.forwarded() {
        let i=x.0.1 as int;
        assert(q[i]==p[i]);
        more_names(p,q,p[i],(k-1) as nat);
    }
}
impl Store {
    pub(super) open spec fn knows(self,o:OriginId)->bool {!o.forwarded() || o.0.1<self.source@.len()}
    pub(super) open spec fn home(self,o:OriginId)->Option<OriginId> {owner(self.source@,o)}
    pub(super) open spec fn same_producer(self,left:OriginId,right:OriginId)->bool {
        self.knows(left) && self.knows(right) && self.home(left)==self.home(right)
    }
    pub(super) closed spec fn valid(self)->bool {hash_map_inv(&self.atoms) && indexed(self.atoms@) && closed(self.source@)}
    pub(super) open spec fn extends(self,z:Self)->bool {
        self.source==z.source && self.atoms@.submap_of(z.atoms@) && z.valid()
    }
    pub(super) closed spec fn full(self)->bool {self.atoms@.len()>u32::MAX}
    proof fn separates(self,a:Datum,b:Datum)
        ensures (a.atom()==b.atom())==(a==b),
            self.valid() && self.atoms@.contains_key(a.atom()) && self.atoms@.contains_key(b.atom()) ==>
                (self.atoms@[a.atom()]==self.atoms@[b.atom()])==(a==b)
    {}
}
impl Datum {
    spec fn posted(self,i:Slot)->Fact {
        match self {Self::Descriptor(p,k)=>Fact::Declare(i,p,k),_=>Fact::Publish(i,self)}
    }
}
type Return=Option<[Slot;3]>;
struct Target { frame:InstanceId,exits:Return,x:Objects }
type Link=(OriginId,Slot);
type Item=(PortId,Payload);
spec fn binding(e:Item,names:Objects,x:Objects,m:Atoms)->Option<Link>{
    match e {
        (PortId::Field(..),Payload::Reference(_,k))=>Some((names[k as int],Slot(((u32::MAX-2) as u32,m[e.1.read(x).atom()])))),
        _=>None,
    }
}
spec fn field_links(b:Batch,names:Objects,x:Objects,m:Atoms)->Seq<Link>{
    b.map_values(|e:Item|binding(e,names,x,m)).filter(|v:Option<Link>|v.is_some()).map_values(|v:Option<Link>|v.unwrap())
}
impl Interface {
    pub(super) closed spec fn links(self,names:Objects,x:Objects,s:Store)->Seq<Link>{
        field_links(self.0@,names,x,s.atoms@)
    }
}
impl Target {
    spec fn sends(self,p:PortId,d:Datum,m:Atoms,z:Facts)->bool {
        match p {
            PortId::Register(r)=>z.contains(d.posted(match self.exits {Some(e)=>e@[r as int],None=>self.frame.at(r)})),
            PortId::Field(i,k,destination)=>{
                let receiver=self.x[i as int];
                let at=Slot((if self.exits is None {(u32::MAX-1) as u32}else{(u32::MAX-2) as u32},m[d.atom()]));
                &&& m.contains_key(d.atom()) && z.contains(d.posted(at))
                &&& z.contains(Fact::Site(Access{group:if destination is Some {receiver.0.0}else{0},object:Object::Local(if destination is Some {destination.unwrap()}else{receiver}),property:k,port:Port::Write(at)}))
            }
        }
    }
    spec fn produces(self,rows:Entries,m:Atoms,q:Facts,y:Facts)->bool {
        generated(q,y,|z:Facts| rows.all(|e:(PortId,Datum)|self.sends(e.0,e.1,m,z)))
    }
}
impl Interface {
    pub(super) closed spec fn fits(self,out:bool,n:nat)->bool {
        &&& covered(self.0@,n)
        &&& forall |i:int| 0<=i<self.0@.len() ==> match (#[trigger] self.0@[i]).0 {
            PortId::Register(r)=>!out || r<3,
            PortId::Field(k,..)=>k<n,
        }
    }
    pub(super) proof fn widen(self,exit:bool,n:nat,m:nat)
        requires self.0@.len()==0 || self.fits(exit,n),n<=m ensures self.fits(exit,m),self.fits(false,m)
    {}
    pub(super) closed spec fn sent(self,dst:InstanceId,exits:Return,x:Objects,m:Store,q:Facts,y:Facts)->bool {
        Target{frame:dst,exits,x}.produces(values(self.0@,x),m.atoms@,q,y)
    }
}
}

verus! {
pub(super) open spec fn owned(a:Transfer,b:Transfer,r:Reader)->bool {
    forall |i:Node,s:Reader| #[trigger] listeners(b.readers@).contains((i,s)) ==> s==r || listeners(a.readers@).contains((i,s))
}
}
