use crate::coverage::{count,replace_at};
verus! {
impl Problem {
    spec fn seeds_at(self)->spec_fn(int)->nat { |i:int| self.seeds(i).len() }
    spec fn seed_count(self)->nat {count(self.base.len(),self.seeds_at())}
}

impl State {
    spec fn accounts(self,offers:nat)->bool {
        self.total().probes==offers+self.total().pairs
    }

    spec fn extends_work(self,z:Self,k:nat)->bool {
        &&& z.total().probes-self.total().probes==k+z.total().pairs-self.total().pairs
        &&& forall|a:nat| #[trigger] self.accounts(a) ==> z.accounts(a+k)
    }
}

impl<S:Keys> Inventories<S> {
    pub(super) closed spec fn accepts(self,source:InventoryId,input:Input)->bool {self@.accepts(source,input)}

    spec fn draining<L:Readers,C:Cache,B:Marks>(self,z:Self,a:Wave<L,C,B>,b:Wave<L,C,B>,
            source:InventoryId,input:Input,remaining:int)->bool {
        &&& self.established() && self@.rows==a.rows && z@.rows==b.rows && z.valid()
        &&& z.problem@==self.problem@.add(source,input) && z.problem@.extends(self.problem@)
        &&& z@.index==self@.index && z.connected@==self.connected@
        &&& z@.total().inspections==self@.total().inspections+(input is Inspection) as nat
        &&& z.problem@.consistent(z@) && a.wakes(b)
        &&& z.pops.probes()>=self.pops.probes()
        &&& costed() ==> z@.frontier().since(self@.frontier(),(z.pops.probes()-self.pops.probes()) as nat)
        &&& costed() ==> z@.total().facts+remaining<=z.problem@.seed_count()+z@.attempts()
        &&& in_flight(self@,z@,remaining) && z@.remaining(z.problem@)>=0
    }

    pub(super) closed spec fn propagated<L:Readers,C:Cache,B:Marks>(self,z:Self,r:Subscriptions<L,C>,s:Subscriptions<L,C>,
            a:Pending<B>,b:Pending<B>,source:InventoryId,input:Input)->bool {
        let p=self.problem@.add(source,input);
        let start=wave(self@,r,a);
        let end=wave(z@,s,b);
        &&& z.established() && z.problem@==p && p.extends(self.problem@)
        &&& z@.index==self@.index && z.connected@==self.connected@
        &&& z@.total().inspections==self@.total().inspections+(input is Inspection) as nat
        &&& start.wakes(end)
        &&& costed() ==> self.problem@.required().subset_of(p.required())
        &&& costed() ==> self@.extends_work(z@,1)
        &&& costed() ==> self.pops.probes()<z.pops.probes() &&
            z.pops.probes()-self.pops.probes()<=1+z@.jobs().rank-self@.jobs().rank
    }
}
}
