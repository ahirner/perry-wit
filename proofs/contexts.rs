use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::index::{published,evidence};
pub(super) open spec fn heap(p:Seq<crate::fact::Fact>,s:Slot,t:&TypeTable)->Option<OriginId> {
    match evidence(published(p,s)) {
        Evidence::One(Value {ty,origin:Provenance::Object(id)}) if t.form(ty) is RecordLiteral || t.form(ty) is ListLiteral=>Some(id),
        _=>None,
    }
}
impl crate::instances::Frames {
    pub(super) open spec fn fields(self,k:(u32,usize))->Seq<(OriginId,Slot)>{
        match self.links@.get(k) {Some(xs)=>xs@,None=>seq![]}
    }
}
impl Dispatch<'_> {
    pub(super) open spec fn home(self,i:Slot)->Slot {
        if self.frames.homes@.contains_key(i.0) {self.frames.homes@[i.0]} else {i}
    }
}
pub(super) open spec fn projected(p:Seq<crate::fact::Fact>,d:&Dispatch,local:Slot,name:Option<OriginId>,result:Option<Demand>)->Slot {
    let base=d.home(local);
    match (result,heap(p,base,d.types)) {
        (Some(x),Some(o))=>if Some(o)==name {x.slot} else {x.fields@.get(o.0).unwrap_or(base)},
        _=>base,
    }
}
pub(super) open spec fn children(p:Seq<crate::fact::Fact>,d:&Dispatch,name:Option<OriginId>,r:Option<Demand>,links:Seq<(OriginId,Slot)>)->Map<(u32,u32),Slot> {
    links.fold_left(Map::empty(),|m:Map<(u32,u32),Slot>,e:(OriginId,Slot)| m.insert(e.0.0,projected(p,d,e.1,name,r)))
}
impl Context {
    pub(super) open spec fn receives(self,p:Seq<crate::fact::Fact>,d:&Dispatch,next:Context,j:usize)->bool {
        let i=self.actor.0;
        let name=heap(p,(self.actor.env())(crate::relation::Place::Result),d.types);
        let c=d.at(i as int,j as int);
        &&& d.frames.valid_site(d.code@,i as int,j as int)
        &&& d.frames.targets@[(i,j)]==next.actor
        &&& next.result matches Some(r) ==> r.slot==self.at(p,d,c.site.result) &&
            r.fields@==children(p,d,name,self.result,d.frames.fields((i,j)))
    }
    pub(super) open spec fn at(self,p:Seq<crate::fact::Fact>,d:&Dispatch,r:u32)->Slot {
        let o=heap(p,(self.actor.env())(crate::relation::Place::Result),d.types);
        projected(p,d,self.actor.at(r),o,self.result)
    }
    pub(super) open spec fn basis(self,d:&Dispatch)->bool {
        let i=self.actor.0 as int;
        &&& i<d.frames.items@.len() && d.frames.active@[i]
        &&& self.result matches Some(x) ==> hash_map_inv(&x.fields)
    }
}
pub(super) open spec fn starts(w:Seq<Context>,roots:usize)->bool {
    roots<=w.len() && forall |i:int| 0<=i<roots ==> #[trigger] w[i]==(Context{actor:InstanceId(i as u32),result:None})
}
#[verifier::opaque]
pub(super) open spec fn located(w:Seq<Context>,m:Map<u32,InstanceId>)->bool {
    &&& forall |i:u32| m.contains_key(i) ==> (#[trigger] m[i]).0<w.len() && w[m[i].0 as int].actor.0==i
    &&& forall |u:int| 0<=u<w.len() ==> {
        let k=(#[trigger] w[u]).actor.0;
        m.contains_key(k) && m[k].0<=u
    }
}
pub(super) open spec fn derived(p:Seq<crate::fact::Fact>,d:&Dispatch,w:Seq<Context>)->bool {
    forall |i:int| 0<=i<w.len() && (#[trigger] w[i]).result is Some ==>
        exists |k:int,j:usize| 0<=k<i && #[trigger] w[k].receives(p,d,w[i],j)
}
impl Contexts {
    pub(super) open spec fn bound(self,d:&Dispatch)->bool {
        self.valid() && forall |i:int| 0<=i<self.nodes@.len() ==> (#[trigger] self.nodes@[i]).basis(d)
    }
    pub(super) open spec fn valid(self)->bool {
        &&& hash_map_inv(&self.ids) && hash_map_inv(&self.first) && located(self.nodes@,self.first@)
        &&& self.nodes@.len()<=u32::MAX
        &&& forall |i:int| 0<=i<self.nodes@.len() ==> self.ids@.get((#[trigger] self.nodes@[i]).key())==Some(InstanceId(i as u32))
        &&& forall |k:Key| self.ids@.contains_key(k) ==> {
            let i=(#[trigger] self.ids@[k]).0 as int;
            i<self.nodes@.len() && self.nodes@[i].key()==k
        }
    }
}
}
