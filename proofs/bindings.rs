verus! {
impl Binding {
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
