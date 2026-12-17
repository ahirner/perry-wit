use crate::{Reader,subscriptions::{CacheModel,marked,unchanged}};

verus! {
spec fn listeners<L:Readers,C>(s:Subscriptions<L,C>,n:nat)->nat
    decreases n,
{
    if n==0 {0} else {listeners(s,(n-1) as nat)+s.dependency(Fact::Inventory(InventoryId((n-1) as u32))).readers.len()}
}

proof fn remaining_listeners<L:Readers,C>(a:Subscriptions<L,C>,b:Subscriptions<L,C>,i:InventoryId,n:nat)
    requires n<=u32::MAX as nat+1,unchanged(a,b,Fact::Inventory(i)),
    ensures
        i.0>=n ==> listeners(a,n)==listeners(b,n),
        i.0<n ==> listeners(a,n)+b.dependency(Fact::Inventory(i)).readers.len()==
            listeners(b,n)+a.dependency(Fact::Inventory(i)).readers.len(),
    decreases n,
{
    if n>0 {
        remaining_listeners(a,b,i,(n-1) as nat);
        let last=Fact::Inventory(InventoryId((n-1) as u32));
        if i.0!=n-1 {assert(a.dependency(last)==b.dependency(last));}
    }
}

struct Wave<L,C,B> {
    g:State,
    readers:Subscriptions<L,C>,
    pending:Pending<B>,
}

spec fn wave<L,C,B>(g:State,readers:Subscriptions<L,C>,pending:Pending<B>)->Wave<L,C,B>{
    Wave{g,readers,pending}
}

impl<L:Readers,C:Cache,B:Marks> Wave<L,C,B> {
    spec fn alerts(self)->nat {self.pending.notices().len()}
    spec fn waiters(self)->nat {listeners(self.readers,self.g.rows.len())}
    spec fn changes(self,b:Self,id:InventoryId)->bool {
        id.0<self.g.rows.len() && self.g.rows[id.0 as int].local!=b.g.rows[id.0 as int].local
    }

    spec fn wakes(self,b:Self)->bool {
        let spent=b.alerts()-self.alerts();
        let delta=b.g.total().facts-self.g.total().facts;
        &&& b.pending.ready() && b.readers.ready()
        &&& self.readers.preserves(b.readers)
        &&& b.g.rows.len()==self.g.rows.len()
        &&& b.alerts()>=self.alerts() && spent+b.waiters()<=self.waiters()+delta
        &&& b.pending.cost()<=self.pending.cost()+2*spent
        &&& b.pending.paid()<=self.pending.paid()+14*spent
        &&& self.pending.notices().is_prefix_of(b.pending.notices())
        &&& b.pending.live().to_set()==self.pending.live().to_set().union(
            b.pending.notices().skip(self.alerts() as int).to_set())
        &&& forall|id:InventoryId| #[trigger] self.changes(b,id) && self.readers.watches(Fact::Inventory(id))
                ==> b.readers.memo().vacant()
        &&& forall|f:Fact| #[trigger] b.readers.dependency(f)!=self.readers.dependency(f)
                ==> f is Inventory
        &&& forall|i:InventoryId| i.0<self.g.rows.len() ==> #[trigger] self.g.rows[i.0 as int].local.is_prefix_of(b.g.rows[i.0 as int].local)
        &&& forall|id:InventoryId| #[trigger] self.changes(b,id) ==>
                self.readers.dependency(Fact::Inventory(id)).readers.to_set().subset_of(
                    b.pending.notices().skip(self.alerts() as int).to_set())
        &&& forall|i:InventoryId| !self.changes(b,i) ==> #[trigger] b.readers.dependency(Fact::Inventory(i))==self.readers.dependency(Fact::Inventory(i))
    }

    proof fn rearrange(self,b:Self,c:Self)
        requires self.wakes(b),b.g.rows==c.g.rows,b.readers==c.readers,b.pending==c.pending,
        ensures self.wakes(c),
    {
        assert forall|i:InventoryId| #[trigger] self.changes(c,i)==self.changes(b,i) by {}
    }

    proof fn consecutive(self,b:Self,c:Self)
        requires self.wakes(b), b.wakes(c),
        ensures self.wakes(c),
    {
        let a=self;
        assert forall|i:InventoryId| i.0<a.g.rows.len() implies #[trigger] a.g.rows[i.0 as int].local.is_prefix_of(c.g.rows[i.0 as int].local) by {
            let j=i.0 as int;
            assert(a.g.rows[j].local.is_prefix_of(b.g.rows[j].local));
            assert(b.g.rows[j].local.is_prefix_of(c.g.rows[j].local));
        }
        assert forall|i:InventoryId| !a.changes(c,i) implies #[trigger] c.readers.dependency(Fact::Inventory(i))==a.readers.dependency(Fact::Inventory(i)) by {
            if i.0<a.g.rows.len() {
                let j=i.0 as int;
                assert(a.g.rows[j].local.is_prefix_of(b.g.rows[j].local));
                assert(b.g.rows[j].local.is_prefix_of(c.g.rows[j].local));
                assert(a.g.rows[j].local =~= b.g.rows[j].local);
            }
            assert(!a.changes(b,i) && !b.changes(c,i));
        }
        assert forall|id:InventoryId| #[trigger] a.changes(c,id) && a.readers.watches(Fact::Inventory(id))
                implies c.readers.memo().vacant() by {
            assert(a.changes(b,id)||b.changes(c,id));
        }
        let x=b.pending.notices().skip(a.alerts() as int);
        let y=c.pending.notices().skip(b.alerts() as int);
        let z=c.pending.notices().skip(a.alerts() as int);
        assert(x+y =~= z);
        vstd::seq_lib::seq_to_set_distributes_over_add(x,y);
        assert(c.pending.live().to_set() =~= a.pending.live().to_set().union(z.to_set()));
        assert forall|id:InventoryId| #[trigger] a.changes(c,id) implies
            a.readers.dependency(Fact::Inventory(id)).readers.to_set().subset_of(z.to_set()) by {
            let f=Fact::Inventory(id);
            if !a.changes(b,id) {
                assert(b.changes(c,id));
                assert(b.readers.dependency(f)==a.readers.dependency(f));
                assert(b.readers.dependency(f).readers.to_set().subset_of(y.to_set()));
            }
        }
        assert(a.pending.notices().is_prefix_of(c.pending.notices()));
    }

    proof fn notified(self,b:Self,id:InventoryId,input:Input)
        requires self.g.ready(),self.g.accepts(id,input),advanced(self.g,b.g,id,input),
            self.readers.ready(),self.pending.ready(),
            if !self.g.rows[id.0 as int].includes(input) && input is Descriptor {
                marked(self.readers,b.readers,self.pending,b.pending,Fact::Inventory(id))
            }else{b.readers==self.readers && b.pending==self.pending},
        ensures self.wakes(b),admitted(self.g,b.g,id,input),
    {
        let a=self;
        let f=Fact::Inventory(id);
        admission(a.g,b.g,id,input);
        if !self.g.rows[id.0 as int].includes(input) && input is Descriptor {
            remaining_listeners(a.readers,b.readers,id,a.g.rows.len());
            assert(b.pending.notices().skip(a.alerts() as int) =~= a.readers.dependency(f).readers);
            crate::worklist::membership(a.pending.live(),a.readers.dependency(f).readers);
        } else {
            assert(a.pending.notices().skip(a.alerts() as int) =~= seq![]);
            assert(Seq::<Reader>::empty().to_set() =~= Set::empty());
            assert(a.pending.live().to_set().union(Set::empty()) =~= a.pending.live().to_set());
        }
        assert forall|i:InventoryId| #[trigger] a.changes(b,i) <==> (!self.g.rows[id.0 as int].includes(input) && input is Descriptor && i==id) by {
            if i!=id && i.0<a.g.rows.len(){assert(a.g.rows[i.0 as int]==b.g.rows[i.0 as int]);}
        }
        assert forall|i:InventoryId| i.0<a.g.rows.len() implies #[trigger] a.g.rows[i.0 as int].local.is_prefix_of(b.g.rows[i.0 as int].local) by {
            if i!=id {assert(a.g.rows[i.0 as int]==b.g.rows[i.0 as int]);}
        }
    }
}
}
