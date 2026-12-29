use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::site::{Action,Operation,Route,Wire,Crossing};
use crate::root::RegisterPlan;
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {crate::index::unrelated,crate::law::charge,crate::law::after,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
use crate::index::chooses;
use crate::index::{partners,deliveries};
spec fn work(t:&TypeTable,s:History,success:bool)->nat {
    crate::law::total(crate::law::arrivals(s),|a:(History,Fact)|
        if success {deliveries(a.0,a.1,t)} else {partners(a.0,a.1,t).len()})
}
pub(super) open spec fn count(d:&Dispatch,b:int)->nat {
    crate::law::total(d.frames.items@.take(b),|id:crate::TemplateId|d.code@[id.0 as int].callbacks@.len())
}
proof fn step(d:&Dispatch,i:int)
    requires 0<=i<d.frames.items@.len()
    ensures count(d,i+1)==count(d,i)+d.summary(i).callbacks@.len()
{assert(d.frames.items@.take(i+1).drop_last() =~=d.frames.items@.take(i));}
proof fn more(d:&Dispatch,i:int,n:int)
    requires 0<=i<=n<=d.frames.items@.len()
    ensures count(d,n)>=count(d,i)
    decreases n-i
{ if i<n {step(d,n-1);more(d,i,n-1);} }
impl Transfer {
    spec fn uniform(self,c:crate::agenda::Invocation,t:&TypeTable,n:int)->bool {
        &&& c.body.rest is None && c.site.receiver is None && c.site.spread is None
        &&& self.at((c.target.env())(Place::Result)).primitive(t)
        &&& n<=c.site.arguments@.len() && forall |k:int| 0<=k<n ==> {
            let actual=c.caller.at(#[trigger] c.site.arguments@[k]);
            self.at(actual).primitive(t) &&
                self.at(actual)==self.at(c.target.at(c.body.parameters@[k]))
        }
    }
    spec fn agrees(self,d:Dispatch,i:int,j:int)->bool {
        let c=d.at(i,j);
        d.frames.shared(c.target) ==> self.uniform(c,d.types,c.body.parameters@.len() as int)
    }
    pub(super) closed spec fn approved(self,d:Dispatch)->bool {
        forall |i:int,j:int| d.frames.valid_site(d.code@,i,j) ==> #[trigger] self.agrees(d,i,j)
    }
    pub(super) closed spec fn history(self)->History { self.index@ }
    pub(super) open spec fn facts(self)->Facts { facts(self.history()) }
    pub(super) open spec fn steady(self,z:Self)->bool {
        &&& self.history()==z.history()
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t)
        &&& forall |i:Slot,r:Reader| self.listens(i,r) ==> #[trigger] z.listens(i,r)
    }
    pub(super) closed spec fn valid(self,t:&TypeTable)->bool {
        &&& self.ready.sound() && self.index.valid(t) && hash_map_inv(&self.readers)
        &&& forall |k:(u32,u32)| self.readers@.contains_key(k) ==> (#[trigger] self.readers@[k])@.no_duplicates()
    }
    spec fn cost(self,z:Self,budget:nat,remaining:nat,t:&TypeTable)->bool {
        let extra=z.index.reads().len()+work(t,self.index@,false)-self.index.reads().len()-work(t,z.index@,false);
        &&& self.index@.is_prefix_of(z.index@)
        &&& z.index.probes()+work(t,self.index@,true)+remaining==self.index.probes()+work(t,z.index@,true)+budget
        &&& extra==0
    }
    pub(super) closed spec fn pending(self)->ISet<Reader>{self.ready@}
    pub(super) closed spec fn jobs(self)->nat{self.ready.order().len()}
    pub(super) open spec fn at(self,i:Slot)->Evidence{crate::index::evidence(crate::index::published(self.history(),i))}
    pub(super) closed spec fn looked(self,z:Self,i:Slot,r:Evidence)->bool {
        self.index@==z.index@ && self.readers==z.readers && self.ready==z.ready && r==self.at(i)
    }
    pub(super) closed spec fn subscribed(self,z:Self,i:Slot,r:Reader)->bool {
        &&& self.index==z.index && self.ready==z.ready
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t)
        &&& forall |j:Slot,s:Reader| #![trigger z.listens(j,s)] #![trigger z.readers@[j.0]@.contains(s)] z.listens(j,s) <==> (j==i && s==r) || self.listens(j,s)
    }
    pub(super) open spec fn armed(self,d:&Dispatch,k:u32,h:usize)->bool {
        let r=Reader(InstanceId(k),h);
        self.pending().contains(r) && self.listens(InstanceId(k).at(d.summary(k as int).callbacks@[h as int].arguments@[0]),r)
    }
    pub(super) open spec fn registered(self,d:&Dispatch,lo:int,i:int,j:nat)->bool {
        forall |k:u32,h:usize| lo<=k<=i && h<(if k==i {j}else{d.summary(k as int).callbacks@.len()}) ==> #[trigger] self.armed(d,k,h)
    }
    pub(super) closed spec fn can_take(self)->bool { self.ready.sound() }
    pub closed spec fn initial(self)->bool { self.history()==Seq::empty() && (forall |t:&TypeTable| #[trigger] self.start(t)) && self.ready@ =~= ISet::empty() }
    pub(super) proof fn begin(self,t:&TypeTable) requires self.initial() ensures self.history()==Seq::empty(),self.start(t) {}
    pub(super) closed spec fn listens(self,i:Slot,r:Reader)->bool {
        (self.readers@.contains_key(i.0) && self.readers@[i.0]@.contains(r))
    }
    spec fn evidence(self,i:Slot)->History {
        self.index@.filter(|f:Fact|match f {
            Fact::Publish(k,_)|Fact::Declare(k,..)=>k==i,
            _=>false,
        })
    }
    pub(super) open spec fn alerts(self,z:Self)->bool {
        forall |i:Slot,r:Reader| #[trigger] self.listens(i,r) ==>
            z.listens(i,r) && (z.pending().contains(r) || self.at(i)==z.at(i))
    }
    spec fn informs(self,z:Self)->bool {
        &&& self.alerts(z)
        &&& self.readers==z.readers && self.ready@<=z.ready@
        &&& forall |i:Slot,r:Reader| self.listens(i,r) ==>
            #[trigger] z.ready@.contains(r) || #[trigger] self.evidence(i)==z.evidence(i)
    }
    pub(super) open spec fn start(self,t:&TypeTable)->bool { self.valid(t) && closed(t,self.facts()) }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.valid(t) && self.informs(z) && self.cost(z,q.size(),0,t) && incremental(t,self.facts(),q@,z.facts())
            && crate::index::once(z.index@,t,self.index@.len() as int)
    }
    pub(super) proof fn solved(self,z:Self,d:Dispatch,i:int,base:Agenda,q:Agenda)
        requires self.saturated(z,q,d.types), d.submitted(base,q,i)
        ensures d.fixed(i,self.facts(),base,z.facts()),crate::fact::sourced(d.types,self.facts().union(q@),z.facts())
    { d.solve(i,self.facts(),base,q,z.facts()); }
    pub(super) closed spec fn scheduled(self,z:Self,out:Option<Reader>)->bool {
        &&& self.index==z.index && self.readers==z.readers
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t)
        &&& z.facts() =~= self.facts() && z.ready.sound() && self.ready.fifo(z.ready,out)
    }

}
impl FramePlan {
    /// Every declared crossing checks its own operand, even for an identity function.
    spec fn validates(self,c:Option<crate::root::Contract>,t:&TypeTable)->bool {
        match (c,self.boundary) {
            (Some(w),Some((s,_)))=>{
                let inputs=t.members(w.params);
                &&& self.at_wire(Wire::Result)==Some(Crossing{port:Wire::Result,value:(self.owner.env())(Place::Result),
                    contract:w.result,source:self.result.storage,target:s.result})
                &&& forall |i:usize| #[trigger] self.at_wire(Wire::Parameter(i))==
                    if i<inputs.len() {Some(Crossing{port:Wire::Parameter(i),value:self.owner.at(i as u32),
                        contract:inputs[i as int],source:s.params@[i as int],target:self.registers@[i as int].site.storage})}
                    else {None}
            },
            (None,None)=>true,
            _=>false,
        }
    }
}
spec fn request(p:Seq<Ty>,i:int,x:Ty)->Need {
    if i<p.len() {Need::Wit(p[i])} else if x==Ty::OPEN {Need::Store} else {Need::Guest(x)}
}
spec fn inputs(c:Option<crate::root::Contract>,t:&TypeTable)->Seq<Ty> {
    match c {Some(w)=>t.members(w.params),None=>seq![]}
}
spec fn requirement(x:Option<crate::root::Contract>)->Need {match x {Some(w)=>Need::Wit(w.result),None=>Need::Store}}
impl Transfer {
    spec fn receiver(self,o:InstanceId,n:int)->Option<crate::engine::relation::OriginId> {
        match crate::index::evidence(crate::index::published(self.index@,o.at(0))) {
            Evidence::One(Value {origin:Provenance::Object(id),..}) if n>0=>Some(id),
            _=>None,
        }
    }
    spec fn unique(self,i:Slot,y:Ty)->bool { crate::index::evidence(crate::index::published(self.index@,i)) matches Evidence::One(x) && x.ty==y }
    spec fn planned<I:Interner>(self,o:InstanceId,p:Seq<Ty>,s:Seq<Ty>,t:&TypeTable,v:Seq<RegisterPlan>)->bool {
        s.len()==v.len() && forall |i:int| 0<=i<s.len() ==> {
            let candidate= #[trigger] v[i];
            let n=request(p,i,s[i]);
            let at=o.at(i as u32);
            (exists |k:bool| #[trigger] chooses::<I>(self.index@,at,t,n,candidate,k))
        }
    }
    pub(super) open spec fn stale(self,d:&Dispatch,i:u32,j:usize)->bool {
        i<d.frames.items@.len() && j<d.summary(i as int).callbacks@.len() && !self.linked(d,i,j)
    }
    pub(super) open spec fn linked(self,d:&Dispatch,i:u32,j:usize)->bool{
        let targets=d.frames.callbacks@;
        let target=targets[(i,j)].0;
        let pos=d.summary(i as int).callbacks@[j as int].arguments@[0];
        &&& targets.contains_key((i,j)) && target<d.frames.items@.len()
        &&& self.at(InstanceId(i).at(pos)).names(d.types,d.frames.items@[target as int])
    }
    spec fn delivered<I:Interner>(self,i:int,d:&Dispatch,out:FramePlan)->bool {
        let c=d.summary(i).contract;
        let t=d.types;
        let at=Slot((i as u32,(u32::MAX-2) as u32));
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let n=requirement(c);
        &&& forall |j:usize| j<d.summary(i).callbacks@.len() ==> #[trigger] self.linked(d,i as u32,j)
        &&& out.validates(c,t)
        &&& out.receiver==self.receiver(out.owner,out.registers@.len() as int)
        &&& out.captures@.len()==d.summary(i).bindings@.len()
        &&& forall |j:int| 0<=j<out.captures@.len() ==> d.summary(i).bindings@[j].selects(self.index@,t,out.owner,#[trigger] out.captures@[j])
        &&& out.aligned(d) && out.owner==InstanceId(i as u32) && self.planned::<I>(out.owner,inputs(c,t),d.summary(i).requests@,t,out.registers@) && (exists |k:bool,v:RegisterPlan| {
            &&& #[trigger] chooses::<I>(self.index@,at,t,n,v,k)
            &&& out.result==v.site.command(at,Action::Cast,true)
            &&& out.result.operation==Operation::Alias(at)
            &&& match c {
            None=>out.boundary is None,
            Some(w)=>out.boundary matches Some((p,mode)) && {
                &&& t.members(w.params).len()<=out.registers@.len() && p.declared::<I>(t,t.members(w.params),w.result) && out.result.route==Route::Validate(w.result)
                &&& (mode is Identity)==(k && self.unique(at,w.result) && (t.form(w.result) matches TyKind::Fixed(Aggregate::Array(y)) ==>
                    self.unique(el,y) && (crate::index::evidence(crate::index::published(self.index@,at)) matches Evidence::One(x) && x.origin is Object)))
            },
        }})
    }
    pub(super) closed spec fn handoff<I:Interner>(self,z:Self,d:&Dispatch,out:Seq<FramePlan>)->bool {
        &&& self.index@==z.index@ && z.valid(d.types) && z.ready==self.ready
        &&& z.readers==self.readers
        &&& forall |i:int| 0<=i<out.len() ==> self.delivered::<I>(i,d,#[trigger] out[i])
    }
}

type Shape = (Seq<crate::TypeHandle>,crate::TypeHandle,Seq<crate::TemplateId>);
impl Dispatch<'_> {
    pub(super) open spec fn bodies(self, plans:Seq<FramePlan>) -> Seq<(u32,Shape)> {
        plans.map_values(|p:FramePlan| {
            let i=p.owner.0;
            let body=self.summary(i as int);
            let parameters=body.parameters@.map_values(|r:u32|p.registers@[r as int].site.storage);
            let callbacks=Seq::new(body.callbacks@.len(),|j:int|
                self.frames.items@[self.frames.callbacks@[(i,j as usize)].0 as int]);
            (self.frames.items@[i as int].0,(parameters,p.result.storage,callbacks))
        })
    }
}
}
