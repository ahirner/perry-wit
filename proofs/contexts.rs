use vstd::std_specs::hash::hash_map_inv;
verus! {
use pliron::r#type::TypeHandle;
use crate::index::{published,evidence};
pub(super) type Key=(u32,Seq<Option<TypeHandle>>);
type History=Seq<crate::fact::Fact>;
type Aliases=Map<(u32,u32),Slot>;
type Groups=Map<u32,Postings<InstanceId>>;
pub(super) open spec fn heap(p:History,s:Slot,t:&TypeTable)->Option<OriginId> {
    match evidence(published(p,s)) {
        Evidence::One(Value {ty,origin:Provenance::Object(id)}) if t.form(ty) is Fixed || t.form(ty) is RecordLiteral || t.form(ty) is Instance || t.form(ty) is ListLiteral || t.form(ty) is PromiseView=>Some(id),
        _=>None,
    }
}
impl crate::instances::Frames {
    pub(super) open spec fn fields(self,k:(u32,usize))->Seq<(OriginId,Slot)>{
        match self.edges@.get(k) {Some(e)=>e.fields@,None=>seq![]}
    }
}
impl Context {
    pub(super) open spec fn projected(self,p:History,d:&Dispatch,local:Slot)->Slot {
        let base=d.frames.homes@.get(local.0).unwrap_or(local);
        match heap(p,base,d.types) {
            Some(o)=>self.aliases@.get(o.0).unwrap_or(base),
            _=>base,
        }
    }
    pub(super) open spec fn at(self,p:History,d:&Dispatch,r:u32)->Slot {
        match self.offer(p,d,r as int) {
            Some(a) if r<d.summary(self.actor.0 as int).arity=>a.source,
            _=>self.projected(p,d,self.actor.at(r))
        }
    }
    pub(super) open spec fn basis(self,d:&Dispatch)->bool {
        let i=self.actor.0 as int;
        &&& i<d.frames.items@.len() && d.frames.active@[i] && hash_map_inv(&self.aliases)
        &&& self.via matches Some((x,j,v)) ==> {
            &&& d.frames.valid_site(d.code@,x.0 as int,j as int) && d.frames.edges@[(x.0,j)].target==self.actor
            &&& v@.len()==d.summary(x.0 as int).requests@.len()
        }
    }
    pub(super) open spec fn initial(self)->bool {
        self.via is None && self.aliases@==Map::empty() && hash_map_inv(&self.aliases)
    }
}
impl Dispatch<'_> {
    pub(super) open spec fn width(self,x:InstanceId)->nat {self.summary(x.0 as int).arity as nat+1}
    pub(super) open spec fn pair(self,p:History,x:InstanceId,j:usize,k:int)->Option<(OriginId,u32)> {
        let c=self.at(x.0 as int,j as int);
        let y=self.frames.edges@[(x.0,j)].target;
        let output=k==c.body.arity;
        let local=if output {(y.env())(Place::Result)}else{y.at(k as u32)};
        let actual=if output {crate::agenda::Actual::Value(c.site.result)}else{c.position(k as usize).1};
        match actual {
            crate::agenda::Actual::Value(r) if heap(p,x.at(r),self.types) is Some =>
                match heap(p,local,self.types){Some(o)=>Some((o,r)),None=>None},
            _=>None,
        }
    }
    pub(super) open spec fn request(self,p:History,x:InstanceId,j:usize,v:Seq<TypeHandle>)->Key {
        let y=self.frames.edges@[(x.0,j)].target;
        (y.0,Seq::new(self.width(y),|k:int|match self.pair(p,x,j,k){Some((_,r))=>Some(v[r as int]),None=>None}))
    }
}
impl Context {
    pub(super) open spec fn key(self,p:History,d:&Dispatch)->Key {
        match self.via {
            Some((x,j,v))=>d.request(p,x,j,crate::instances::handles(v@)),
            None=>(self.actor.0,Seq::new(d.width(self.actor),|_:int| None)),
        }
    }
    pub(super) open spec fn offer(self,p:History,d:&Dispatch,k:int)->Option<RegisterPlan>{
        match self.via {
            Some((x,j,v))=> match d.pair(p,x,j,k) {Some((_,r))=>Some(v@[r as int]),None=>None},
            None=>None,
        }
    }
    pub(super) open spec fn output(self,p:History,d:&Dispatch)->Slot{
        let body=d.summary(self.actor.0 as int);
        match self.offer(p,d,body.arity as int) {
            Some(a) if !body.asynchronous=>a.source,
            _=>self.projected(p,d,(self.actor.env())(Place::Result)),
        }
    }
    pub(super) open spec fn children(self,p:History,d:&Dispatch,x:Seq<(OriginId,Slot)>)->Aliases {
        x.fold_left(Map::empty(),|m:Aliases,e:(OriginId,Slot)| m.insert(e.0.0,self.projected(p,d,e.1)))
    }
    pub(super) open spec fn bound(self,p:History,d:&Dispatch,j:usize,v:Seq<RegisterPlan>,base:Aliases,n:nat)->Aliases decreases n {
        if n==0 {base} else {
            let prev=self.bound(p,d,j,v,base,(n-1) as nat);
            let c=d.at(self.actor.0 as int,j as int);
            match d.pair(p,self.actor,j,n-1) {
                Some((o,r))=>prev.insert(o.0,if n-1==c.body.arity && c.pending(){self.projected(p,d,c.exits()[0])}else{v[r as int].source}),
                None=>prev,
            }
        }
    }
    #[verifier::opaque]
    pub(super) open spec fn applies(self,p:History,d:&Dispatch,next:Context,j:usize,v:Seq<RegisterPlan>)->bool {
        let n=d.summary(next.actor.0 as int).arity;
        let links=d.frames.fields((self.actor.0,j));
        let base=if d.pair(p,self.actor,j,n as int) is Some {self.children(p,d,links)} else {Map::empty()};
        next.aliases@==self.bound(p,d,j,v,base,n as nat+1)
    }
}
pub(super) open spec fn starts(w:Seq<Context>,roots:usize)->bool {
    roots<=w.len() && forall |i:int| 0<=i<roots ==> (#[trigger] w[i]).actor==InstanceId(i as u32) && w[i].initial()
}
#[verifier::opaque]
pub(super) open spec fn located(w:Seq<Context>,m:Groups)->bool {
    &&& forall |i:u32| m.contains_key(i) ==> (#[trigger] m[i])@.len()>0
    &&& forall |i:u32,j:int| m.contains_key(i) && 0<=j<m[i]@.len() ==> {
        let k=(#[trigger] m[i]@[j]).0 as int;
        k<w.len() && w[k].actor.0==i
    }
    &&& forall |u:int| 0<=u<w.len() ==> {
        let k=(#[trigger] w[u]).actor.0;
        m.contains_key(k) && m[k]@[0].0<=u
    }
}
use crate::engine::construction::Interner;
impl Context {
    pub(super) open spec fn supports<I:Interner>(self,p:History,t:&TypeTable)->bool {
        self.via matches Some((_,_,v)) ==> forall |a:RegisterPlan| #[trigger] v@.contains(a) ==> a.authorized::<I>(p,t)
    }
}
impl Context {
    #[verifier::opaque]
    pub(super) open spec fn follows(self,p:History,d:&Dispatch,prior:Seq<Context>)->bool {
        match self.via {
            None => self.initial(),
            Some((o,j,v)) => exists |parent:Context| prior.contains(parent) && parent.actor==o &&
                #[trigger] parent.applies(p,d,self,j,v@)
        }
    }
}
pub(super) open spec fn derived<I:Interner>(p:History,d:&Dispatch,w:Seq<Context>)->bool {
    forall |i:int| 0<=i<w.len() ==> {
        let x=#[trigger] w[i];
        x.basis(d) && x.supports::<I>(p,d.types) && x.follows(p,d,w.take(i))
    }
}
impl Contexts {
    pub(super) open spec fn valid(self)->bool {
        hash_map_inv(&self.groups) && located(self.nodes@,self.groups@) && self.nodes@.len()<=u32::MAX
    }
}
}
