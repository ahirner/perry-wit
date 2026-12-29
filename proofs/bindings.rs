verus! {
use crate::law::arrivals;
type Arrival=(Seq<Event>,Event);
spec fn observers(h:Seq<Event>)->Seq<Observer> {
    h.filter(|e:Event|e is Observe).map_values(|e:Event|match e {Event::Observe(o,_)=>o,_=>arbitrary()})
}
spec fn later(h:Seq<Event>)->bool {
    arrivals(h).any(|a:Arrival| observers(a.0).len()>0 && a.1 matches Event::Declare { value:true,.. })
}
impl Binding {
    pub(super) closed spec fn records(self,h:Seq<Event>)->bool {
        &&& self.initialized == arrivals(h).any(|a:Arrival| observers(a.0).len()==0 && a.1 is Declare)
        &&& self.uses.reads == h.any(|e:Event|e is Read || e is Update)
        &&& self.uses.passes == h.any(|e:Event|e is Forward)
        &&& self.uses.writes == (later(h) || h.any(|e:Event|e is Assign ||
            (e matches Event::Update(k) && !(self.scope matches Scope::Iteration(i) && k==Some(i))) ||
            (e matches Event::Forward(u) && u.writes) || e matches Event::Declare {value:true,repeated:true}))
        &&& self.observers@ =~= observers(h)
        &&& self.repeated == h.any(|e:Event|e matches Event::Observe(_,true))
    }
    spec fn confined(self,p:Seq<crate::fact::Fact>,t:&TypeTable,f:InstanceId,n:int)->bool {
        forall |i:int| 0<=i<n ==> crate::index::local(p,Object::Local(OriginId((f.0,#[trigger] self.observers@[i].allocation))),t)
    }
    spec fn delay(self,p:Seq<crate::fact::Fact>,t:&TypeTable,f:InstanceId,n:int)->bool {
        self.owns(n) && forall |i:int| 0<=i<n ==>
            crate::index::until_return(p,Object::Local(OriginId((f.0,#[trigger] self.observers@[i].allocation))),t)
    }
    spec fn constant(self,n:int)->bool {
        self.initialized && !self.uses.writes && forall |i:int| 0<=i<n ==> !(#[trigger] self.observers@[i]).uses.writes
    }
    spec fn owns(self,n:int)->bool {
        !self.repeated && forall |i:int| 0<=i<n ==> !(#[trigger] self.observers@[i]).uses.passes
    }
    pub(super) closed spec fn selects(self,p:Seq<crate::fact::Fact>,t:&TypeTable,f:InstanceId,x:Exposure,c:Capture)->bool {
        let n=self.observers@.len() as int;
        let stable=self.constant(n);
        let local=self.confined(p,t,f,n);
        let unique=self.owns(n) && n==1;
        &&& c.slot==self.slot && c.scope==self.scope && c.simulates()
        &&& (c.mode is Snapshot)==(n>0 && stable)
        &&& (c.mode is Frame)==(n>0 && !stable && local)
        &&& (c.mode is Owner)==(!stable && !local && unique)
        &&& c.mode matches Mode::Owner(o) ==> self.observers@[0].allocation==o
        &&& (c.mode is OnEscape)==(n>0 && !stable && !local && !unique && self.delay(p,t,f,n))
    }
}
}
