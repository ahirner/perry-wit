use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::index::{published,evidence};
pub(super) open spec fn heap(p:Seq<crate::fact::Fact>,s:Slot,t:&TypeTable)->Option<OriginId> {
    match evidence(published(p,s)) {
        Evidence::One(Value {ty,origin:Provenance::Object(id)}) if t.form(ty) is RecordLiteral || t.form(ty) is ListLiteral=>Some(id),
        _=>None,
    }
}
impl Frames {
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
type Shapes=Seq<Option<Layout>>;
pub(super) open spec fn connected(w:Seq<Context>,d:&Dispatch,a:Shapes)->bool{
    &&& w.len()==a.len()
    &&& forall |i:int| 0<=i<w.len() ==> {
        let c=#[trigger] w[i];
        let l=#[trigger] a[i];
        &&& c.basis(d)
        &&& l matches Some(x) && x.safe(w.len()) && x.calls@.len()==d.summary(c.actor.0 as int).calls@.len()
    }
}
pub(super) open spec fn maps(w:Seq<Context>,d:&Dispatch,a:Shapes,f:Frames,n:int)->bool{
    &&& f.items@.len()==n && f.active@.len()==n && f.items@.len()<=u32::MAX
    &&& hash_map_inv(&f.targets) && hash_map_inv(&f.first) && hash_map_inv(&f.homes) && hash_map_inv(&f.links)
    &&& forall |u:u32| f.first@.contains_key(u) ==> (#[trigger] f.first@[u]).0<n && w[f.first@[u].0 as int].actor.0==u
    &&& forall |i:int| #![trigger f.items@[i]] #![trigger f.active@[i]] #![trigger w[i]] 0<=i<n ==> {
        let k=w[i].actor;
        &&& f.items@[i]==d.frames.items@[k.0 as int] && f.active@[i]
        &&& f.first@.contains_key(k.0) && f.first@[k.0].0<=i && w[f.first@[k.0].0 as int].actor==k
    }
    &&& forall |i:u32,j:usize| i<n && j<a[i as int].unwrap().calls@.len() ==> {
        &&& #[trigger] f.targets@.contains_key((i,j))
        &&& f.targets@[(i,j)].0==a[i as int].unwrap().calls@[j as int]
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
        &&& hash_map_inv(&self.ids)
        &&& self.nodes@.len()<=u32::MAX
        &&& forall |i:int| 0<=i<self.nodes@.len() ==> self.ids@.get((#[trigger] self.nodes@[i]).key())==Some(InstanceId(i as u32))
        &&& forall |k:Key| self.ids@.contains_key(k) ==> {
            let i=(#[trigger] self.ids@[k]).0 as int;
            i<self.nodes@.len() && self.nodes@[i].key()==k
        }
    }
}
}
