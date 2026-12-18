use crate::walk::{Universe,canonical,support,width,Walk,Contents as _};
verus! {
impl Problem {
    spec fn receives(self,source:OriginId,t:InventoryId)->bool {
        let k=self.base[t.0 as int].address.1;
        exists|i:int|0<=i<self.base.len() && #[trigger] self.base[i].address==(source,k) && self.outgoing(i).contains(t)
    }

    spec fn certified(self,links:Map<Context,Members>,u:Universe)->bool {
        forall|c:Context| #[trigger] links.contains_key(c) ==> c.1.0<self.base.len() && canonical(u,links[c]) &&
            forall|s:OriginId| #[trigger] support(u,links[c]).contains(s) ==> self.receives(s,c.1)
    }

    spec fn scoped(self,p:Problem,t:InventoryId,ids:Set<OriginId>)->bool {
        forall|i:int,x:InventoryId|0<=i<self.base.len() && #[trigger] self.outgoing(i).contains(x) ==>
            (i<p.base.len() && p.outgoing(i).contains(x)) ||
            (x==t && self.base[i].address.1==p.base[t.0 as int].address.1 && ids.contains(self.base[i].address.0))
    }
}

pub(super) closed spec fn connectable<H:CatalogModel>(a:&H,c:Context,m:Members)->bool{
    let g=a.graph();
    let u=a.sources().sets;
    &&& access(a) && g.has(c.1) && Inventories::<H::Fields>::foundations()
    &&& g.problem@.certified(g.connected@,u)
    &&& canonical(u,m) && u.valid()
    &&& forall|s:OriginId| #[trigger] support(u,m).contains(s) ==> s.0<a.sources().objects.len()
    &&& g@.rows.len()+change(a,c,m).required(u).len()<=u32::MAX as nat+1
}

pub(super) closed spec fn change<H:CatalogModel>(a:&H,c:Context,m:Members)->Difference {
    let cache=a.graph().connected@;
    Difference{current:m,prior:if cache.contains_key(c){cache[c]}else{Members::Empty}}
}

spec fn accepts_sources<H:CatalogModel>(a:&H,t:InventoryId,k:Inventory,d:Difference,depth:u32)->bool{
    let g=a.graph();
    let u=a.sources().sets;
    &&& access(a) && g.has(t) && g@.rows[t.0 as int].address.1==k
    &&& Inventories::<H::Fields>::foundations()
    &&& d.legal(u,depth)
    &&& canonical(u,d.current) && canonical(u,d.prior)
    &&& forall|s:OriginId| #[trigger] d.inputs(u).contains(s) ==> s.0<a.sources().objects.len()
    &&& g@.rows.len()+d.required(u).len()<=u32::MAX as nat+1
}

spec fn advanced_to<H:CatalogModel>(a:&H,b:&H,t:InventoryId,ids:Set<OriginId>)->bool{
    let x=a.graph();
    let y=b.graph();
    let r=a.subscriptions();
    let s=b.subscriptions();
    &&& access(a) && access(b) && a.sources()==b.sources()
    &&& x.has(t) && y.has(t)
    &&& y@.rows[t.0 as int].address==x@.rows[t.0 as int].address
    &&& y@.rows.len()<=x@.rows.len()+ids.len()
    &&& r.preserves(s)
    &&& forall|i:InventoryId| i.0<x@.rows.len() && #[trigger] r.watches(Fact::Inventory(i))
        && x.local(i)!=y.local(i) ==> s.memo().vacant()
    &&& y.problem@.extends(x.problem@) && y.problem@.scoped(x.problem@,t,ids)
    &&& forall|k:Key| x.problem@.seeds(t.0 as int).contains(k)==y.problem@.seeds(t.0 as int).contains(k)
    &&& forall|s:OriginId| #[trigger] ids.contains(s) ==> y.problem@.receives(s,t)
}

spec fn wired<H:CatalogModel>(a:&H,b:&H,t:InventoryId,ids:Set<OriginId>)->bool{
    &&& advanced_to(a,b,t,ids)
    &&& costed() ==> b.graph()@.total().inspections==a.graph()@.total().inspections+ids.len()
    &&& b.graph().connected@==a.graph().connected@
}

pub(super) closed spec fn connected<H:CatalogModel>(a:&H,b:&H,c:Context,m:Members)->bool{
    let u=a.sources().sets;
    let y=b.graph();
    &&& advanced_to(a,b,c.1,change(a,c,m).inputs(u))
    &&& costed() ==> y@.total().inspections==a.graph()@.total().inspections+change(a,c,m).required(u).len()
    &&& y.connected@==a.graph().connected@.insert(c,m)
    &&& y.problem@.certified(y.connected@,u)
    &&& forall|s:OriginId| #[trigger] support(u,m).contains(s) ==> y.problem@.receives(s,c.1)
}

spec fn recorded<H:CatalogModel>(a:&H,b:&H,c:Context,m:Members)->bool{
    &&& connectable(a,c,m) && access(b) && a.sources()==b.sources() && a.subscriptions()==b.subscriptions()
    &&& a.graph().problem==b.graph().problem && a.graph()@.rows==b.graph()@.rows
    &&& b.graph().connected@==a.graph().connected@.insert(c,m)
}

proof fn begin_links<H:CatalogModel>(a:&H,b:&H,c:Context,m:Members,d:Difference,k:Inventory)
    requires recorded(a,b,c,m),d==change(a,c,m),k==a.graph()@.rows[c.1.0 as int].address.1,
    ensures accepts_sources(b,c.1,k,d,walk::RADIX_HEIGHT),
{
    walk::pair(a.sources().sets,d.current,d.prior);
}

proof fn linked_sources<H:CatalogModel>(a:&H,x:&H,b:&H,c:Context,m:Members)
    requires recorded(a,x,c,m),wired(x,b,c.1,change(a,c,m).required(a.sources().sets)),
    ensures connected(a,b,c,m),
{
    let d=change(a,c,m);
    let u=a.sources().sets;
    vstd::set_lib::lemma_len_subset(d.required(u),d.inputs(u));
    let end=b.graph().problem@;
    assert forall|s:OriginId| #[trigger] d.inputs(u).contains(s) implies end.receives(s,c.1) by {
        assert(d.previous(u).contains(s) || d.required(u).contains(s));
    }
}

proof fn wired_twice<H:CatalogModel>(a:&H,b:&H,c:&H,t:InventoryId,x:Set<OriginId>,y:Set<OriginId>)
    requires wired(a,b,t,x),wired(b,c,t,y),x.disjoint(y),
    ensures wired(a,c,t,x.union(y)),
{
    vstd::set_lib::lemma_set_disjoint_lens(x,y);
}
}
