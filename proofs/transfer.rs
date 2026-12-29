use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::site::{Action,Operation,Route};
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
pub(super) type Lay=spec_fn(Carrier<Storage>, TypeHandle)->bool;
#[verifier::prophetic]
pub(super) open spec fn layouts<E,F:FnMut(Carrier<Storage>)->Result<TypeHandle,E>>(f:F)->Lay {
    |s:Carrier<Storage>,h:TypeHandle| f.ensures((s,),Ok(h))
}
use crate::index::{partners,deliveries};
spec fn work(t:&TypeTable,s:History,success:bool)->nat decreases s.len() {
    if s.len()==0 {0} else {
        let p=s.drop_last();
        work(t,p,success)+if success {deliveries(p,s.last(),t)} else {partners(p,s.last(),t).len()}
    }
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
    /// A frame may keep a plan only while every candidate retains the same permissions.
    spec fn invalidates(self,z:Self,t:&TypeTable)->bool {
        use crate::member::Object::Local;
        use crate::index::local;
        &&& forall |o:crate::relation::OriginId| o.0.0<self.observing ==>
            #[trigger] z.ready@.contains(Reader::Body(InstanceId(o.0.0))) ||
            local(self.index@,Local(o),t)==local(z.index@,Local(o),t)
        &&& forall |i:Slot| i.0.0<self.observing && i.0.1!=u32::MAX ==>
            #[trigger] z.ready@.contains(Reader::Body(InstanceId(i.0.0))) ||
            (forall |s:Storage| #[trigger] crate::index::retains(self.index@,i,t,s)==crate::index::retains(z.index@,i,t,s))
    }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.valid(t) && self.informs(z) && self.invalidates(z,t) && self.cost(z,q.size(),0,t,true) && incremental(t,self.facts(),q@,z.facts())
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
    spec fn covers_writes(self,i:Slot,t:&TypeTable,shape:Storage)->bool {
        crate::index::safe(self.index@,i,t,shape)
    }
}
spec fn request(x:Ty)->Need {if x==Ty::OPEN {Need::Store} else {Need::Guest(x)}}
spec fn requirement(x:Option<crate::root::Contract>)->Need {match x {Some(w)=>Need::Wit(w.result),None=>Need::Store}}
spec fn chooses(log:History,i:Slot,t:&TypeTable,need:Need,lay:Lay,out:Site,a:Option<Addressing>,kept:bool)->bool {
    exists |d:crate::types::Decision| #[trigger] crate::index::selection(log,i,t,need,d,kept) &&
        out.access==d.access && lay(d.storage,out.storage) && out.simulates() &&
        (a matches Some(view) ==> view==crate::root::addressing(d.storage))
}
impl Transfer {
    spec fn unique(self,i:Slot,y:Ty)->bool { crate::index::evidence(crate::index::published(self.index@,i)) matches Evidence::One(x) && x.ty==y }
    spec fn planned(self,o:InstanceId,s:Seq<Ty>,t:&TypeTable,lay:Lay,v:Seq<RegisterPlan>)->bool {
        s.len()==v.len() && forall |i:int| 0<=i<s.len() ==> {
            let candidate= #[trigger] v[i];
            let n=request(s[i]);
            let at=o.at(i as u32);
            (exists |k:bool| #[trigger] chooses(self.index@,at,t,n,lay,candidate.site,Some(candidate.addressing),k))
        }
    }
    spec fn delivered(self,i:int,d:&Dispatch,lay:Lay,out:FramePlan)->bool {
        let c=d.summary(i).contract;
        let t=d.types;
        let at=Slot((i as u32,(u32::MAX-2) as u32));
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let n=requirement(c);
        &&& out.captures@.len()==d.summary(i).bindings@.len()
        &&& forall |j:int| 0<=j<out.captures@.len() ==> d.summary(i).bindings@[j].selects(self.index@,t,out.owner,d.summary(i).exposure,#[trigger] out.captures@[j])
        &&& out.owner==InstanceId(i as u32) && self.planned(out.owner,d.summary(i).requests@,t,lay,out.registers@) && (exists |k:bool,v:Site| {
            &&& #[trigger] chooses(self.index@,at,t,n,lay,v,None,k)
            &&& out.result==v.command(at,Action::Cast,true)
            &&& out.result.operation==Operation::Alias(at)
            &&& match c {
            None=>out.boundary is None,
            Some(w)=>out.boundary matches Some((p,mode)) && {
                &&& p==w.params && out.result.route==Route::Validate(w.result)
                &&& (mode is Identity)==(k && self.unique(at,w.result) && (t.form(w.result) matches TyKind::Array(y) ==>
                    self.unique(el,y) && (crate::index::evidence(crate::index::published(self.index@,at)) matches Evidence::One(x) && x.origin is Object)))
            },
        }})
    }
    pub(super) closed spec fn handoff(self,z:Self,d:&Dispatch,lay:Lay,out:Seq<FramePlan>)->bool {
        &&& self.index@==z.index@ && z.valid(d.types) && z.ready==self.ready
        &&& z.readers==self.readers && z.observing>=self.observing && z.observing>=d.frames.items@.len()
        &&& forall |i:Slot,r:Reader| #[trigger] self.listens(i,r) ==> z.listens(i,r)
        &&& forall |s:Slot| s.0.0<d.frames.items@.len() && s.0.1!=u32::MAX ==>
            #[trigger] z.listens(s,Reader::Body(InstanceId(s.0.0)))
        &&& forall |i:int| 0<=i<out.len() ==> self.delivered(i,d,lay,#[trigger] out[i])
    }
}
}
