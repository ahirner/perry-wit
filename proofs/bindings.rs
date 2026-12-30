verus! {
use crate::law::arrivals;
use crate::{InstanceId,TypeTable,OriginId,member::Object,capture::{Capture,Mode}};
type Arrival=(Seq<Event>,Event);
pub(super) open spec fn observers(h:Seq<Event>)->Seq<Observer> {
    h.filter(|e:Event|e is Observe).map_values(|e:Event|match e {Event::Observe(o,_)=>o,_=>arbitrary()})
}
pub(super) open spec fn later(h:Seq<Event>)->bool {
    arrivals(h).any(|a:Arrival| observers(a.0).len()>0 && a.1 matches Event::Declare { value:true,.. })
}
impl Binding {
    #[verifier::opaque]
    pub(super) open spec fn records(self,h:Seq<Event>)->bool {
        &&& self.initialized == arrivals(h).any(|a:Arrival| a.1 is Declare && observers(a.0).len()==0)
        &&& self.uses.reads == h.any(|e:Event|e is Read || e is Update)
        &&& self.uses.passes == h.any(|e:Event|e is Forward)
        &&& self.uses.writes == (later(h) || h.any(|e:Event|e is Assign ||
            (e matches Event::Update(k) && !(self.scope matches Scope::Iteration(i) && k==Some(i))) ||
            (e matches Event::Forward(u) && u.writes) || e matches Event::Declare {value:true,repeated:true}))
        &&& self.observers@ =~= observers(h)
        &&& self.repeated == h.any(|e:Event|e matches Event::Observe(_,true))
    }
    pub(super) open spec fn confined(self,p:Seq<crate::fact::Fact>,t:&TypeTable,f:InstanceId,n:int,returns:bool)->bool {
        forall |i:int| 0<=i<n ==> crate::index::local(p,Object::Local(OriginId((f.0,#[trigger] self.observers@[i].allocation))),t,returns)
    }
    pub(super) open spec fn delay(self,p:Seq<crate::fact::Fact>,t:&TypeTable,f:InstanceId,n:int)->bool {
        self.owns(n) && self.confined(p,t,f,n,false)
    }
    pub(super) open spec fn constant(self,n:int)->bool {
        self.initialized && !self.uses.writes && forall |i:int| 0<=i<n ==> !(#[trigger] self.observers@[i]).uses.writes
    }
    pub(super) open spec fn owns(self,n:int)->bool {
        !self.repeated && forall |i:int| 0<=i<n ==> !(#[trigger] self.observers@[i]).uses.passes
    }
    #[verifier::opaque]
    pub(super) open spec fn selects(self,p:Seq<crate::fact::Fact>,t:&TypeTable,f:InstanceId,c:Capture)->bool {
        let n=self.observers@.len() as int;
        let stable=self.constant(n);
        let local=self.confined(p,t,f,n,true);
        let unique=self.owns(n) && n==1;
        &&& c.slot==self.slot && c.scope==self.scope && c.simulates()
        &&& c.reservation==if self.initialized {None} else {Some(self.window)}
        &&& (c.mode is Snapshot)==(n>0 && stable)
        &&& (c.installation() is Snapshot)==(n>0 && stable)
        &&& forall |h:Seq<Event>| #[trigger] self.records(h) && n>0 &&
            (c.installation() is AtDeclaration || c.installation() is Snapshot) ==>
                arrivals(h).any(|a:Arrival| a.1 is Declare && observers(a.0).len()==0)
        &&& (c.mode is Frame)==(n>0 && !stable && local)
        &&& (c.mode is Owner)==(!stable && !local && unique)
        &&& c.mode matches Mode::Owner(o) ==> self.observers@[0].allocation==o
        &&& (c.mode is OnEscape)==(n>0 && !stable && !local && !unique && self.delay(p,t,f,n))
    }
}
}
