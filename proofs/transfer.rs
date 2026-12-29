use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::site::{Action,Operation,Route,Wire,Crossing};
use crate::root::RegisterPlan;
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {crate::law::charge,crate::law::after,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
use crate::index::chooses;
use crate::index::{partners,deliveries};
spec fn work(t:&TypeTable,s:History,success:bool)->nat {
    crate::law::total(crate::law::arrivals(s),|a:(History,Fact)|
        if success {deliveries(a.0,a.1,t)} else {partners(a.0,a.1,t).len()})
}
impl Transfer {
    pub(super) closed spec fn facts(self)->Facts { facts(self.index@) }
    pub(super) closed spec fn valid(self,t:&TypeTable)->bool {
        &&& self.ready.sound() && self.index.valid(t) && hash_map_inv(&self.readers)
        &&& forall |k:(u32,u32)| self.readers@.contains_key(k) ==> (#[trigger] self.readers@[k])@.no_duplicates()
    }
    spec fn cost(self,z:Self,budget:nat,remaining:nat,t:&TypeTable,done:bool)->bool {
        let extra=z.index.reads().len()+work(t,self.index@,false)-self.index.reads().len()-work(t,z.index@,false);
        &&& self.index@.is_prefix_of(z.index@)
        &&& z.index.probes()+work(t,self.index@,true)+remaining==self.index.probes()+work(t,z.index@,true)+budget
        &&& if done { crate::index::rescan(self.index@.len(),z.index@.len(),self.observing,extra) } else {extra==0}
    }
    pub(super) closed spec fn can_take(self)->bool { self.ready.sound() }
    pub closed spec fn initial(self)->bool {(forall |t:&TypeTable| #[trigger] self.valid(t)) && self.observing==0 && self.facts() =~= ISet::empty() && self.ready@ =~= ISet::empty()}
    spec fn listens(self,i:Slot,r:Reader)->bool {
        (i.0.0<self.observing && i.0.1!=u32::MAX && r==Reader::Body(InstanceId(i.0.0))) ||
        (self.readers@.contains_key(i.0) && self.readers@[i.0]@.contains(r))
    }
    spec fn evidence(self,i:Slot)->History {
        self.index@.filter(|f:Fact|match f {
            Fact::Publish(k,_)|Fact::Declare(k,..)=>k==i,
            _=>false,
        })
    }
    spec fn informs(self,z:Self)->bool {
        &&& self.observing==z.observing && self.readers==z.readers && self.ready@<=z.ready@
        &&& forall |i:Slot,r:Reader| self.listens(i,r) ==>
            #[trigger] z.ready@.contains(r) || #[trigger] self.evidence(i)==z.evidence(i)
    }
    pub(super) closed spec fn start(self,t:&TypeTable)->bool { self.valid(t) && closed(t,self.facts()) }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.valid(t) && self.informs(z) && crate::index::invalidates(self.index@,z.index@,t,self.observing,z.ready@) && self.cost(z,q.size(),0,t,true) && incremental(t,self.facts(),q@,z.facts())
            && crate::index::once(z.index@,t,self.index@.len() as int)
    }
    pub(super) closed spec fn scheduled(self,z:Self,out:Option<Reader>)->bool {
        &&& z.facts() =~= self.facts() && z.ready.sound() && self.ready.fifo(z.ready,out)
    }
    pub(super) closed spec fn observed(self,z:Self,i:Slot,r:Reader,t:&TypeTable,a:Seq<Ty>,out:Evidence)->bool {
        &&& self.index@==z.index@ && z.listens(i,r) && self.ready==z.ready
        &&& forall |u:&TypeTable| #[trigger] self.valid(u) ==> z.valid(u)
        &&& forall |j:Slot,s:Reader| #[trigger] z.listens(j,s) <==> (j==i && s==r) || self.listens(j,s)
        &&& out==crate::index::evidence(crate::index::published(self.index@,i)) && a.to_set()==crate::index::alternatives(self.index@,i,t)
        &&& z.index.reads()==self.index.reads()+crate::index::published(self.index@,i)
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
    spec fn delivered<I:Interner>(self,i:int,d:&Dispatch,out:FramePlan)->bool {
        let c=d.summary(i).contract;
        let t=d.types;
        let at=Slot((i as u32,(u32::MAX-2) as u32));
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let n=requirement(c);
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
        &&& z.readers==self.readers && z.observing>=self.observing && z.observing>=d.frames.items@.len()
        &&& forall |i:Slot,r:Reader| #[trigger] self.listens(i,r) ==> z.listens(i,r)
        &&& forall |s:Slot| s.0.0<d.frames.items@.len() && s.0.1!=u32::MAX ==>
            #[trigger] z.listens(s,Reader::Body(InstanceId(s.0.0)))
        &&& forall |i:int| 0<=i<out.len() ==> self.delivered::<I>(i,d,#[trigger] out[i])
    }
}
}
