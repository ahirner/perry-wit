verus! {
// Every live fact entered as a distinct seed or consumed a delivery.
spec fn seed_sum(rows:Seq<Premise>)->nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {seed_sum(rows.drop_last())+rows.last().keys.len()}
}

impl Problem {
    spec fn seed_count(self)->nat {seed_sum(self.base)}
}

proof fn seed_change(rows:Seq<Premise>,i:int,r:Premise)
    requires 0<=i<rows.len(),
    ensures seed_sum(rows.update(i,r))+rows[i].keys.len()==seed_sum(rows)+r.keys.len(),
    decreases rows.len(),
{
    if i+1==rows.len(){assert(rows.update(i,r).drop_last() =~= rows.drop_last());}
    else {
        assert(rows.update(i,r).drop_last() =~= rows.drop_last().update(i,r));
        seed_change(rows.drop_last(),i,r);
    }
}

proof fn bounded_output(p:Problem,b:State,a:State,src:InventoryId,input:Input)
    requires p.consistent(b),b.accepts(src,input),admitted(b,a,src,input),
    ensures a.total().facts-b.total().facts<=p.add(src,input).seed_count()-p.seed_count(),
{
    let i=src.0 as int;
    let q=p.add(src,input);
    assert(p.represents(i,b.rows[i]));
    seed_change(p.base,i,q.base[i]);
    if let Input::Descriptor(k)=input {
        if p.seeds(i).contains(k){assert(b.rows[i].local.to_set().contains(k));}
    }
}

impl<L:Readers,C:Cache,B:Marks> Wave<L,C,B> {
    spec fn spent(self,b:Self,work:int)->int {
        let changes=b.g.total().facts-self.g.total().facts;
        work + b.g.total().image_work+b.g.index.len()+3*changes+
            b.alerts()-self.alerts()+b.pending.paid()-self.pending.paid()
    }

    spec fn expense(self,b:Self,p:Problem,offers:nat,work:int)->bool {
        let n=p.size(p.base.len());
        let inputs=p.extent()+2*offers+15*self.waiters();
        &&& self.spent(b,work)<=inputs+4*n.exports+4*n.edges+5*n.pairs+19*n.facts
        &&& self.spent(b,work)<=inputs+23*p.seed_count()+4*n.edges+28*n.pairs
        &&& p.narrow() ==> self.spent(b,work)<=inputs+23*p.seed_count()+32*n.edges
        &&& forall|c:nat| #[trigger] p.fanout(c) ==>
                self.spent(b,work)<=inputs+4*n.exports+4*n.edges+5*(c*n.facts)+19*n.facts
    }

    proof fn charged<S:Keys>(self,b:Self,z:Inventories<S>)
        requires self.wakes(b),realizes(z.problem@,b.g),b.g==z@,z.amortized(),
        ensures self.expense(b,z.problem@,z.offers@,z.work@),complexity(z.problem@,z.offers@,z.work@,z@.total().probes),
    {
        let p=z.problem@;
        budget(p,z);
    }
}

impl<S:Keys> Inventories<S> {
    pub(super) closed spec fn accepts(self,source:InventoryId,input:Input)->bool {self@.accepts(source,input)}

    spec fn draining<L:Readers,C:Cache,B:Marks>(self,z:Self,a:Wave<L,C,B>,b:Wave<L,C,B>,
            source:InventoryId,input:Input,done:nat,remaining:int)->bool {
        &&& self.established() && self@==a.g && z@==b.g && z.valid()
        &&& z.problem@==self.problem@.add(source,input) && z.problem@.extends(self.problem@)
        &&& z@.index==self@.index && z.connected@==self.connected@
        &&& z.offers@==self.offers@+1 && z.work@==self.work@
        &&& z.high@>=self.high@ && (space() && costed() ==> z.high@<=z@.limit())
        &&& z.problem@.consistent(z@) && a.wakes(b)
        &&& costed() ==> self@.discharged().subset_of(z@.discharged())
        &&& costed() ==> z@.total().facts+remaining<=z.problem@.seed_count()+z@.attempts()
        &&& on_budget(self@,z@,done,remaining) && z@.capacity()>=0
    }

    pub(super) closed spec fn propagated<L:Readers,C:Cache,B:Marks>(self,z:Self,r:Subscriptions<L,C>,s:Subscriptions<L,C>,
            a:Pending<B>,b:Pending<B>,source:InventoryId,input:Input)->bool {
        let p=self.problem@.add(source,input);
        let start=wave(self@,r,a);
        let end=wave(z@,s,b);
        &&& z.established() && z.problem@==p && p.extends(self.problem@)
        &&& z@.index==self@.index && z.connected@==self.connected@
        &&& z.offers@==self.offers@+1 && z.high@>=self.high@ && z.high@>=z@.resident(0)
        &&& start.wakes(end)
        &&& costed() ==> start.expense(end,p,z.offers@,z.work@)
        &&& costed() ==> self.problem@.required().subset_of(p.required())
        &&& costed() ==> z@.total().probes-self@.total().probes==1+z@.total().pairs-self@.total().pairs
        &&& costed() ==> z.work@-self.work@<=2+z@.total().budget()-self@.total().budget()+z@.total().pairs-self@.total().pairs
    }
}
}
