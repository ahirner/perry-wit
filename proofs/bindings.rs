verus! {
spec fn observers(h:Seq<Event>)->Seq<Event> { h.filter(|e:Event|e is Observe) }
spec fn later(h:Seq<Event>)->bool {
    exists |i:int,j:int| 0<=i<j<h.len() && #[trigger] h[i] is Observe &&
        (#[trigger] h[j] matches Event::Declare { value:true,.. })
}
impl Binding {
    pub(super) closed spec fn records(self,h:Seq<Event>)->bool {
        let start = h.filter(|e:Event|e is Declare || e is Observe);
        &&& self.initialized == (start.len()>0 && start[0] is Declare)
        &&& self.uses.reads == h.any(|e:Event|e is Read || e is Update)
        &&& self.uses.passes == h.any(|e:Event|e is Forward)
        &&& self.uses.writes == (later(h) || h.any(|e:Event|e is Assign || e is Update ||
            (e matches Event::Forward(u) && u.writes) || e matches Event::Declare {value:true,repeated:true}))
        &&& self.observers@ =~= observers(h).map_values(|e:Event|match e {Event::Observe(o,_)=>o,_=>arbitrary()})
        &&& self.repeated == h.any(|e:Event|e matches Event::Observe(_,true))
    }
    proof fn append(self,e:Event,h:Seq<Event>)
        requires self.records(h)
        ensures self.observers@.len()>0 ==> h.filter(|v:Event| v is Declare || v is Observe).len()>0,
            later(h.push(e))==(later(h) || (self.observers@.len()>0 && e matches Event::Declare {value:true,..}))
    {
        let p=h.push(e);
        if self.observers@.len()>0 {
            let f=observers(h)[0];
            h.lemma_filter_pred(|v:Event|v is Observe,0);
            assert(observers(h).contains(f));
            h.lemma_filter_contains_rev(|v:Event|v is Observe,f);
            let k=h.index_of(f);
            h.lemma_filter_contains(|v:Event| v is Declare || v is Observe,k);
            assert(p[k] is Observe); assert(p[h.len() as int]==e);
        }
        if later(h) {
            let (i,j)=choose |i:int,j:int| 0<=i<j<h.len() && #[trigger] h[i] is Observe &&
                (#[trigger] h[j] matches Event::Declare { value:true,.. });
            assert(p[i]==h[i] && p[j]==h[j]);
        }
        if later(p) {
            let (i,j)=choose |i:int,j:int| 0<=i<j<p.len() && #[trigger] p[i] is Observe &&
                (#[trigger] p[j] matches Event::Declare { value:true,.. });
            h.lemma_filter_contains(|v:Event|v is Observe,i);
            assert(observers(h).len()>0);
            if j<h.len() {assert(h[j]==p[j]);assert(later(h));}
            else {assert(p[j]==e);}
        }
    }

    spec fn confined(self,p:Seq<crate::fact::Fact>,t:&TypeTable,f:InstanceId,n:int)->bool {
        forall |i:int| 0<=i<n ==> crate::index::local(p,Object::Local(OriginId((f.0,#[trigger] self.observers@[i].allocation))),t)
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
        &&& (c.mode is OnEscape)==(n>0 && !stable && !local && !unique && x is Return)
    }
}
}
