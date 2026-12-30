verus! {
use vstd::std_specs::hash::hash_map_inv;
impl View for PortId {type V=Self;open spec fn view(&self)->Self{*self}}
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
type Item=(PortId,Value);
type Entries=Seq<Item>;
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
impl Names {
    spec fn knows(self,d:Value)->bool {
        d.object() matches Some(o) ==> singleton(o) || self.objects@.contains(o)
    }
    spec fn ordinal(self,d:Value)->Option<usize> {
        match d.object() { Some(o) if !singleton(o)=>Some(self.ids@[o.0]), _=>None }
    }
}
impl Interface {
    spec fn covers(self,n:Names)->bool {
        forall |i:int| 0<=i<self.0@.len() ==> n.knows((#[trigger] self.0@[i]).1)
    }
    pub(super) closed spec fn stamp(self,n:Names)->Seq<Word>{
        self.0@.map_values(|e:Item|e.0.word(e.1,n.ordinal(e.1)))
    }
    /// Equal observations can be sent into any common binding.
    pub(super) proof fn congruent(self,a:Names,b:Self,c:Names,x:Objects)
        requires self.stamp(a)==b.stamp(c)
        ensures transport(self.0@,a,x)==transport(b.0@,c,x)
    {
        assert(self.0@.len()==self.stamp(a).len() && b.0@.len()==b.stamp(c).len());
        assert forall |i:int| 0<=i<self.0@.len() implies
            #[trigger] transport(self.0@,a,x)[i]==transport(b.0@,c,x)[i] by {
            assert(self.stamp(a)[i]==b.stamp(c)[i]);
        }
        assert(transport(self.0@,a,x)=~=transport(b.0@,c,x));
    }
}
spec fn datum(f:Fact)->Value{match f {Fact::Publish(_,x)=>x,_=>arbitrary()}}
spec fn loads(p:PortId,r:Log)->Entries {
    r.map_values(|f:Fact|(p,datum(f)))
}

/// Module and boundary allocations are stable across activations and call bindings.
pub(super) open spec fn singleton(o:OriginId)->bool {(o.0.0==0 && o.0.1<u32::MAX) || o.0.0>=crate::relation::GLOBAL ||
    o.0.0<crate::relation::FORMAL && crate::relation::INPUT_BASE<=o.0.1<crate::relation::INPUT_BASE+crate::relation::LOCAL_LIMIT}
spec fn project(e:Item,n:Names,x:Objects)->Item {
    (e.0, match e.1.object() {
        Some(id) if !singleton(id)=>e.1.on(x[n.ids@[id.0] as int]),
        _=>e.1,
    })
}
pub(super) closed spec fn transport(s:Entries,n:Names,x:Objects)->Entries {
    s.map_values(|e:Item| project(e,n,x))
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
        &&& seed.objects@.is_prefix_of(x.objects@) && out.fits(returns(args),x)
        &&& introduced(out.0@,seed.objects@.len(),x.objects@)
        &&& x.valid() && out.0@==self.data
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

spec fn introduced(b:Entries,base:nat,x:Objects)->bool {
    forall |i:usize,z:Entries,y:Objects| base<=i<x.len() && b.is_prefix_of(z) && x.is_prefix_of(y) ==>
        #[trigger] crate::law::reachable(edges(z,y,base),i)
}
spec fn edges(b:Entries,x:Objects,base:nat) -> crate::law::Rule<usize> {
    |i:usize, from:Option<usize>| exists |j:int| 0<=j<b.len() && {
        let (port,d)=#[trigger] b[j];
        port.parent(base)==from && d.object()==Some(x[i as int])
    }
}
impl Interface {
    /// Every new identity has a finite path from a root or a previously named object.
    pub(super) closed spec fn rooted(self,base:nat,x:Objects)->bool {
        forall |i:usize| base<=i<x.len() ==> !singleton(x[i as int]) &&
            #[trigger] crate::law::reachable(edges(self.0@,x,base),i)
    }

    pub(super) open spec fn observed(self,t:Transfer,z:Transfer,x:Names,a:Roots,m:usize,r:Reader)->bool {
        &&& t.steady(z) && t.ready==z.ready
        &&& owned(t,z,r) && Self::dependencies(t,z,x,a,m,r)
        &&& x.valid() && self.fits(returns(a),x)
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
        &&& self.fits(returns(a),x) && self.0@==q.data
        &&& forall |k:Node| q.reads.contains(k) ==> #[trigger] listeners(t.readers@).contains((k,r))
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
pub(super) open spec fn reply(x:Objects,g:usize,n:nat,s:u32)->Objects {
    Seq::new(n,|i:int| if i<x.len() {x[i]} else if i==x.len() {OriginId::module(g)}
        else {OriginId((((if g==0 {crate::relation::GLOBAL} else {crate::relation::RETURNED})+s) as u32,(i-x.len()-1) as u32))})
}
impl Binding<'_> {
    pub(super) open spec fn valid(self)->bool {
        self matches Binding::Reply {actuals,group,site,_count} ==>
            group<crate::relation::FORMAL && site<crate::relation::FORMAL && actuals@.len()<_count<=u32::MAX
    }
    pub(super) open spec fn image(self)->Objects {
        match self {
            Self::Entry(x)=>x@,
            Self::Reply{actuals,group,site,_count}=>reply(actuals@,group,_count as nat,site),
        }
    }
}
impl Store {
    pub(super) closed spec fn valid(self)->bool {hash_map_inv(&self.atoms) && indexed(self.atoms@)}
    pub(super) open spec fn extends(self,z:Self)->bool {
        self.atoms@.submap_of(z.atoms@) && z.valid()
    }
    pub(super) closed spec fn full(self)->bool {self.atoms@.len()>u32::MAX}
    proof fn separates(self,a:Value,b:Value)
        ensures (a.atom()==b.atom())==(a==b),
            self.valid() && self.atoms@.contains_key(a.atom()) && self.atoms@.contains_key(b.atom()) ==>
                (self.atoms@[a.atom()]==self.atoms@[b.atom()])==(a==b)
    {}
}
type Return=Option<[Slot;3]>;
struct Target { frame:InstanceId,exits:Return,x:Objects }
type Link=(OriginId,Slot);
spec fn field_links(b:Entries,names:Names,x:Objects,m:Atoms)->Seq<Link>{
    b.map_values(|e:Item|match (e.0,e.1.object()) {
        (PortId::Field(..),Some(o)) if !singleton(o)=>Some((o,Slot(((u32::MAX-2) as u32,m[e.1.on(x[names.ids@[o.0] as int]).atom()])))),
        _=>None,
    }).filter(|v:Option<Link>|v.is_some()).map_values(|v:Option<Link>|v.unwrap())
}
impl Interface {
    pub(super) closed spec fn links(self,names:Names,x:Objects,s:Store)->Seq<Link>{
        field_links(self.0@,names,x,s.atoms@)
    }
}
impl Target {
    spec fn sends(self,p:PortId,d:Value,m:Atoms,z:Facts)->bool {
        match p {
            PortId::Register(r)=>z.contains(Fact::Publish(match self.exits {Some(e)=>e@[r as int],None=>self.frame.at(r)},d)),
            PortId::Field(i,k,destination)=>{
                let receiver=self.x[i as int];
                let at=Slot((if self.exits is None {(u32::MAX-1) as u32}else{(u32::MAX-2) as u32},m[d.atom()]));
                &&& m.contains_key(d.atom()) && z.contains(Fact::Publish(at,d))
                &&& z.contains(Fact::Site(Access{group:if destination is Some {receiver.0.0}else{0},object:Object::Local(if destination is Some {destination.unwrap()}else{receiver}),property:k,port:Port::Write(at)}))
            }
        }
    }
    spec fn produces(self,rows:Entries,m:Atoms,q:Facts,y:Facts)->bool {
        generated(q,y,|z:Facts| rows.all(|e:(PortId,Value)|self.sends(e.0,e.1,m,z)))
    }
}
impl Interface {
    pub(super) closed spec fn fits(self,out:bool,n:Names)->bool {
        &&& n.valid() && self.covers(n)
        &&& forall |i:int| 0<=i<self.0@.len() ==> match (#[trigger] self.0@[i]).0 {
            PortId::Register(r)=>!out || r<3,
            PortId::Field(k,..)=>k<n.objects@.len(),
        }
    }
    pub(super) closed spec fn sent(self,dst:InstanceId,exits:Return,names:Names,x:Objects,m:Store,q:Facts,y:Facts)->bool {
        Target{frame:dst,exits,x}.produces(transport(self.0@,names,x),m.atoms@,q,y)
    }
}
}

verus! {
pub(super) open spec fn owned(a:Transfer,b:Transfer,r:Reader)->bool {
    forall |i:Node,s:Reader| #[trigger] listeners(b.readers@).contains((i,s)) ==> s==r || listeners(a.readers@).contains((i,s))
}
}
