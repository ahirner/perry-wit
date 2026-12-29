verus! {
use vstd::std_specs::hash::hash_map_inv;
impl View for PortId {type V=Self;open spec fn view(&self)->Self{*self}}
impl View for Payload {type V=Self;open spec fn view(&self)->Self{*self}}
impl Names {
    pub closed spec fn valid(self)->bool {
        &&& hash_map_inv(&self.ids)
        &&& forall |k:int| 0<=k<self.objects@.len() ==> {
            let o=#[trigger] self.objects@[k];
            self.ids@.contains_key(o.0) && self.ids@[o.0]==k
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
type Batch=Seq<(PortId,Payload)>;
type Entries=ISet<(PortId,Datum)>;
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
impl Payload {
    spec fn legal(self,n:nat)->bool {
        match self { Self::Plain(d)=>d.object() is None,Self::Reference(_,i)=>i<n }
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
    b.map_values(|e:(PortId,Payload)|(e.0,e.1.read(x))).to_iset()
}
spec fn datum(f:Fact)->Datum{match f {Fact::Publish(_,x)=>x,_=>arbitrary()}}
spec fn loads(p:PortId,r:Log)->Entries {
    r.map_values(|f:Fact|(p,datum(f))).to_iset()
}
proof fn more(b:Batch,x:Objects,y:Objects,p:PortId,d:Datum,v:Payload,r:Log,a:Slot)
    requires covered(b,x.len()),x.is_prefix_of(y),v.legal(y.len()),v.read(y)==d
    ensures covered(b.push((p,v)),y.len()),values(b.push((p,v)),y)==values(b,x).insert((p,d)),
        loads(p,r.push(Fact::Publish(a,d)))==loads(p,r).insert((p,d))
{
    let f=|e:(PortId,Payload)|(e.0,e.1.read(y));
    let g=|z:Fact|(p,datum(z));
    assert(b.push((p,v)).map_values(f) =~= b.map_values(|e:(PortId,Payload)|(e.0,e.1.read(x))).push((p,d))) by {
        assert forall |i:int| 0<=i<b.len() implies (#[trigger] b[i]).1.read(y)==b[i].1.read(x) by {
            if let Payload::Reference(_,k)=b[i].1 {assert(x[k as int]==y[k as int]);}
        }
    }
    assert(r.push(Fact::Publish(a,d)).map_values(g) =~= r.map_values(g).push((p,d)));
    assert(values(b.push((p,v)),y) =~= values(b,x).insert((p,d)));
    assert(loads(p,r.push(Fact::Publish(a,d))) =~= loads(p,r).insert((p,d)));
}

type Roots=Seq<(u32,Slot)>;
pub(super) open spec fn subscribed(t:Transfer,a:Roots,n:nat,r:Reader)->bool {
    forall |i:int| 0<=i<n ==> t.watchers().contains((Node::Slot((#[trigger] a[i]).1),r))
}
pub(super) open spec fn returns(a:Roots)->bool {
    forall |i:int| 0<=i<a.len() ==> (#[trigger] a[i]).0<3
}
struct Query {data:Entries,reads:ISet<Node>}
impl Query {
    spec fn empty()->Self {Self{data:ISet::empty(),reads:ISet::empty()}}
    spec fn watch(self,n:Node)->Self { Self{reads:self.reads.insert(n),..self} }
    spec fn column(self,h:Log,p:PortId,k:Slot)->Self {
        let n=Node::Slot(k);
        Self {data:self.data.union(loads(p,history(h,n))),..self.watch(n)}
    }
    spec fn args(h:Log,r:Roots)->Self decreases r.len() {
        if r.len()==0 {Self::empty()} else {
            Self::args(h,r.drop_last()).column(h,PortId::Register(r.last().0),r.last().1)
        }
    }
    spec fn fields(self,h:Log,i:usize,m:usize,w:Log)->Self decreases w.len() {
        if w.len()==0 {self} else {
            let prev=self.fields(h,i,m,w.drop_last());
            match w.last() {
                Fact::Site(Access{property:p,port:Port::Write(k),..}) if i>=m || k.0.0!=u32::MAX-1
                    =>prev.column(h,PortId::Field(i,p),k),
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
    spec fn tracks(self,t:Transfer,z:Transfer,r:Reader)->bool {
        forall |k:Node| #[trigger] z.watchers().contains((k,r)) ==
            (t.watchers().contains((k,r)) || self.reads.contains(k))
    }
    spec fn seen(self,b:Batch,n:Names,t:Transfer,r:Reader)->bool {
        &&& covered(b,n.objects@.len()) && n.valid()
        &&& values(b,n.objects@)==self.data
        &&& forall |k:Node| self.reads.contains(k) ==> #[trigger] listeners(t.readers@).contains((k,r))
    }
}
impl PortId {
    spec fn parent(self) -> Option<usize> {
        match self { Self::Register(_) => None, Self::Field(i,_) => Some(i) }
    }
}

spec fn link(e:(PortId,Payload),i:usize)->bool {
    (e.1 matches Payload::Reference(_,k) && k==i) && (e.0.parent() matches Some(k) ==> k<i)
}
spec fn earlier(b:Batch,i:usize)->bool {
    exists |j:int| 0<=j<b.len() && #[trigger] link(b[j],i)
}
spec fn introduced(b:Batch,n:nat)->bool {
    forall |i:usize| i<n ==> #[trigger] earlier(b,i)
}
spec fn edges(b:Batch) -> crate::law::Rule<usize> {
    |i:usize, from:Option<usize>| exists |j:int| 0<=j<b.len() && {
        let (port,x)=#[trigger] b[j];
        port.parent()==from && (x matches Payload::Reference(_,k) && k==i)
    }
}
proof fn trace(b:Batch,i:usize)
    requires introduced(b,(i+1) as nat)
    ensures crate::law::reachable(edges(b),i)
    decreases i
{
    assert(earlier(b,i));
    let j=choose |j:int| 0<=j<b.len() && link(b[j],i);
    let p=b[j].0.parent();
    if let Some(k)=p {trace(b,k);}
    crate::law::follow(edges(b),p,i);
}

impl Interface {
    /// Every object in the request has a finite path from an actual argument.
    pub(super) closed spec fn rooted(self,n:nat)->bool {
        forall |i:usize| i<n ==> #[trigger] crate::law::reachable(edges(self.0@),i)
    }

    pub(super) closed spec fn dependencies(t:Transfer,z:Transfer,x:Names,a:Roots,m:usize,r:Reader)->bool {
        Query::args(t.history(),a).scan(t.history(),x.objects@,m).tracks(t,z,r)
    }
    pub(super) proof fn still(self,t:Transfer,z:Transfer,x:Names,a:Roots,m:usize,r:Reader)
        requires self.captures(t,x,a,m,r),t.history()==z.history(),t.watchers()<=z.watchers()
        ensures self.captures(z,x,a,m,r)
    {}
    pub(super) closed spec fn captures(self,t:Transfer,x:Names,a:Roots,m:usize,r:Reader)->bool {
        Query::args(t.history(),a).scan(t.history(),x.objects@,m).seen(self.0@,x,t,r)
    }
}
}

verus! {
proof fn distinct(a:Datum,b:Datum) ensures (a.atom()==b.atom())==(a==b) {}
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
    if x.0.0!=u32::MAX {Some(x)}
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
    if n>0 && x.0.0==u32::MAX && x.0.1<p.len(){stable(p,(n-1) as nat,p[x.0.1 as int]);}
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
    assert(x.0.0==u32::MAX && i<p.len());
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
    requires x.0.0==u32::MAX,x.0.1<p.len()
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
    forall |i:int| 0<=i<p.len() ==> (#[trigger] p[i]).0.0!=u32::MAX || p[i].0.1<p.len()
}
proof fn more_names(p:Objects,q:Objects,x:OriginId,k:nat)
    requires closed(p),p.is_prefix_of(q),x.0.0!=u32::MAX || x.0.1<p.len()
    ensures step(p,x,k)==step(q,x,k)
    decreases k
{
    if k>0 && x.0.0==u32::MAX {
        let i=x.0.1 as int;
        assert(q[i]==p[i]);
        more_names(p,q,p[i],(k-1) as nat);
    }
}
impl Store {
    pub(super) open spec fn knows(self,o:OriginId)->bool {o.0.0!=u32::MAX || o.0.1<self.source@.len()}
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
        requires self.valid(),self.atoms@.contains_key(a.atom()),self.atoms@.contains_key(b.atom()),a!=b
        ensures self.atoms@[a.atom()]!=self.atoms@[b.atom()]
    {distinct(a,b);}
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
    proof fn linked(self,b:Batch,i:int,m:Atoms,n:Atoms,names:Objects)
        requires 0<=i<b.len(),m.submap_of(n),self.delivered(b.take(i),m,ISet::full())
        ensures field_links(b.take(i+1),names,self.x,n)==match binding(b[i],names,self.x,n) {
            Some(x)=>field_links(b.take(i),names,self.x,m).push(x),None=>field_links(b.take(i),names,self.x,m),
        }
    {
        broadcast use Seq::<_>::lemma_push_map_commute,Seq::<_>::lemma_filter_push;
        let f=|e:Item|binding(e,names,self.x,n);
        let g=|e:Item|binding(e,names,self.x,m);
        let u=b.take(i);
        assert(u.map_values(f) =~= u.map_values(g)) by {
            assert forall |j:int| 0<=j<i implies f(#[trigger] u[j])==g(u[j]) by {
                let d=u[j].1.read(self.x);
                assert(self.sends(u[j].0,d,m,ISet::full()));
                if u[j].0 is Field {assert(m.contains_key(d.atom()));assert(n.dom().contains(d.atom()));assert(n[d.atom()]==m[d.atom()]);}
            }
        }
        assert(b.take(i+1)==u.push(b[i]));
    }
    spec fn legal(self,p:PortId)->bool {
        match p {
            PortId::Register(r)=>self.exits is None || r<3,
            PortId::Field(i,_)=>i<self.x.len(),
        }
    }
    spec fn sends(self,p:PortId,d:Datum,m:Atoms,z:Facts)->bool {
        match p {
            PortId::Register(r)=>z.contains(d.posted(match self.exits {Some(e)=>e@[r as int],None=>self.frame.at(r)})),
            PortId::Field(i,k)=>{
                let at=Slot((if self.exits is None {(u32::MAX-1) as u32}else{(u32::MAX-2) as u32},m[d.atom()]));
                &&& m.contains_key(d.atom()) && z.contains(d.posted(at))
                &&& z.contains(Fact::Site(Access{object:Object::Local(self.x[i as int]),property:k,port:Port::Write(at)}))
            }
        }
    }
    spec fn delivered(self,b:Batch,m:Atoms,z:Facts)->bool {
        forall |i:int| 0<=i<b.len() ==> {let (p,v)=#[trigger] b[i];self.sends(p,v.read(self.x),m,z)}
    }
    proof fn append(self,b:Batch,i:int,m:Atoms,n:Atoms,z:Facts)
        requires 0<=i<b.len(),m.submap_of(n),self.delivered(b.take(i),m,ISet::full())
        ensures self.delivered(b.take(i+1),n,z)==(self.delivered(b.take(i),m,z) &&
            self.sends(b[i].0,b[i].1.read(self.x),n,z))
    {
        assert(self.delivered(b.take(i),m,z)==self.delivered(b.take(i),n,z)) by {
            assert forall |j:int| 0<=j<i implies {
                let (p,v)=#[trigger] b[j];let d=v.read(self.x);
                self.sends(p,d,n,z)==self.sends(p,d,m,z)
            } by {
                assert(b.take(i)[j]==b[j]);
                let d=b[j].1.read(self.x);
                assert(self.sends(b[j].0,d,m,ISet::full()));
                if b[j].0 is Field {assert(m.contains_key(d.atom()));assert(n.dom().contains(d.atom()));assert(n[d.atom()]==m[d.atom()]);}
            }
        }
        assert(b.take(i+1)[i]==b[i]);
    }
}
impl Interface {
    pub(super) closed spec fn fits(self,out:bool,n:nat)->bool {
        &&& covered(self.0@,n)
        &&& forall |i:int| 0<=i<self.0@.len() ==> match (#[trigger] self.0@[i]).0 {
            PortId::Register(r)=>!out || r<3,
            PortId::Field(k,_)=>k<n,
        }
    }
    pub(super) proof fn empty(self)
        requires self.0@.len()==0
        ensures forall |n:nat| #[trigger] self.fits(true,n)
    {}
    pub(super) proof fn widen(self,exit:bool,n:nat,m:nat)
        requires self.fits(exit,n),n<=m ensures self.fits(exit,m),self.fits(false,m)
    {}
    pub(super) closed spec fn sent(self,dst:InstanceId,exits:Return,x:Objects,m:Store,q:Facts,y:Facts)->bool {
        let t=Target{frame:dst,exits,x};
        generated(q,y,|z:Facts|t.delivered(self.0@,m.atoms@,z))
    }
}
}

verus! {
pub(super) open spec fn owned(a:Transfer,b:Transfer,r:Reader)->bool {
    forall |i:Node,s:Reader| #[trigger] listeners(b.readers@).contains((i,s)) ==> s==r || listeners(a.readers@).contains((i,s))
}
}
