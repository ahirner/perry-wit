use crate::{Reader,subscriptions::{CacheModel,marked}};

verus! {
spec fn listeners<L:Readers,C>(s:Subscriptions<L,C>)->spec_fn(int)->nat {
    |i:int| s.dependency(Fact::Inventory(InventoryId(i as u32))).readers.len()
}

struct Wave<L,C,B> {
    rows:Seq<Snapshot>,
    readers:Subscriptions<L,C>,
    pending:Pending<B>,
}

spec fn wave<L,C,B>(g:State,readers:Subscriptions<L,C>,pending:Pending<B>)->Wave<L,C,B>{
    Wave{rows:g.rows,readers,pending}
}

impl<L:Readers,C:Cache,B:Marks> Wave<L,C,B> {
    spec fn alerts(self)->nat {self.pending.notices().len()}
    spec fn waiters(self)->nat {count(self.rows.len(),listeners(self.readers))}
    spec fn changes(self,b:Self,id:InventoryId)->bool {
        id.0<self.rows.len() && self.rows[id.0 as int].local!=b.rows[id.0 as int].local
    }

    spec fn wakes(self,b:Self)->bool {
        let sent=b.alerts()-self.alerts();
        let delta=sum(b.rows).facts-sum(self.rows).facts;
        &&& b.readers.ready()
        &&& self.readers.preserves(b.readers)
        &&& b.rows.len()==self.rows.len()
        &&& b.alerts()>=self.alerts() && sent+b.waiters()<=self.waiters()+delta
        &&& self.pending.offers(b.pending,b.pending.notices().skip(self.alerts() as int))
        &&& forall|f:Fact| #[trigger] b.readers.dependency(f)!=self.readers.dependency(f) ==> f is Inventory
        &&& forall|i:InventoryId| #![trigger self.notified_row(b,i)]
            #![trigger self.readers.watches(Fact::Inventory(i))] self.notified_row(b,i)
    }

    spec fn notified_row(self,b:Self,i:InventoryId)->bool {
        let f=Fact::Inventory(i);
        let j=i.0 as int;
        &&& j<self.rows.len() ==> self.rows[j].local.is_prefix_of(b.rows[j].local)
        &&& if self.changes(b,i) {
            &&& self.readers.watches(f) ==> b.readers.memo().vacant()
            &&& self.readers.dependency(f).readers.to_set().subset_of(b.pending.notices().skip(self.alerts() as int).to_set())
        }else{b.readers.dependency(f)==self.readers.dependency(f)}
    }

    #[verifier::spinoff_prover]
    proof fn consecutive(self,b:Self,c:Self)
        requires self.wakes(b), b.wakes(c),
        ensures self.wakes(c),
    {
        hide(Subscriptions::watches);
        let a=self;
        let x=b.pending.notices().skip(a.alerts() as int);
        let y=c.pending.notices().skip(b.alerts() as int);
        let z=c.pending.notices().skip(a.alerts() as int);
        assert(x+y =~= z) by {};
        vstd::seq_lib::seq_to_set_distributes_over_add(x,y);
        crate::coverage::concatenate(a.pending.live(),x,y,|r:Reader|Some(r));
        assert(a.pending.offers(c.pending,z)) by {assert(a.pending.notices()+z =~= c.pending.notices());}
        assert forall|i:InventoryId| #[trigger] a.notified_row(c,i) by {
            assert(a.notified_row(b,i) && b.notified_row(c,i));
            if !a.changes(c,i) && i.0<a.rows.len() {
                let j=i.0 as int;
                assert(a.rows[j].local =~= b.rows[j].local);
            }
        }
    }

    #[verifier::spinoff_prover]
    proof fn notified(self,b:Self,g:State,h:State,id:InventoryId,input:Input)
        requires self.rows==g.rows,b.rows==h.rows,g.ready(),g.accepts(id,input),advanced(g,h,id,input),
            self.readers.ready(),self.pending.ready(),
            if !self.rows[id.0 as int].includes(input) && input is Descriptor {
                marked(self.readers,b.readers,self.pending,b.pending,Fact::Inventory(id))
            }else{b.readers==self.readers && b.pending==self.pending},
        ensures self.wakes(b),admitted(g,h,id,input),
    {
        let a=self;
        let f=Fact::Inventory(id);
        admission(g,h,id,input);
        if !self.rows[id.0 as int].includes(input) && input is Descriptor {
            assert forall|i:int| 0<=i<a.rows.len() && i!=id.0 implies
                #[trigger] listeners(a.readers)(i)==listeners(b.readers)(i) by {}
            replace_at(a.rows.len(),id.0 as int,listeners(a.readers),listeners(b.readers));
            assert(b.pending.notices().skip(a.alerts() as int) =~= a.readers.dependency(f).readers);
        }
    }
}
}
