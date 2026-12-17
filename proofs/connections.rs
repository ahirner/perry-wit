use crate::walk::{Universe,canonical,member,width,Walk,Contents as _};
verus! {
impl Problem {
    spec fn receives(self,source:OriginId,t:InventoryId)->bool {
        let k=self.base[t.0 as int].address.1;
        exists|i:int|0<=i<self.base.len() && #[trigger] self.base[i].address==(source,k) && self.outgoing(i).contains(t)
    }

    spec fn certified(self,links:Map<Context,Members>,u:Universe)->bool {
        forall|c:Context| #[trigger] links.contains_key(c) ==> c.1.0<self.base.len() && canonical(u,links[c]) &&
            forall|s:OriginId| #[trigger] member(u,links[c],s) ==> self.receives(s,c.1)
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
    &&& forall|s:OriginId| #[trigger] member(u,m,s) ==> s.0<a.sources().objects.len()
    &&& g@.rows.len()+32*width(u,m)<=u32::MAX as nat+1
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
    &&& forall|i:InventoryId| i.0<x@.rows.len() && r.watches(Fact::Inventory(i))
        && x.local(i)!=y.local(i) ==> s.memo().vacant()
    &&& y.problem@.extends(x.problem@) && y.problem@.scoped(x.problem@,t,ids)
    &&& y.high@>=x.high@
    &&& forall|k:Key| x.problem@.seeds(t.0 as int).contains(k)==y.problem@.seeds(t.0 as int).contains(k)
    &&& forall|s:OriginId| #[trigger] ids.contains(s) ==> y.problem@.receives(s,t)
}

spec fn wired<H:CatalogModel>(a:&H,b:&H,t:InventoryId,ids:Set<OriginId>)->bool{
    &&& advanced_to(a,b,t,ids)
    &&& b.graph().connected@==a.graph().connected@
}

pub(super) closed spec fn connected<H:CatalogModel>(a:&H,b:&H,c:Context,m:Members)->bool{
    let u=a.sources().sets;
    let y=b.graph();
    &&& advanced_to(a,b,c.1,change(a,c,m).inputs(u))
    &&& y.connected@==a.graph().connected@.insert(c,m)
    &&& y.problem@.certified(y.connected@,u)
    &&& forall|s:OriginId| #[trigger] member(u,m,s) ==> y.problem@.receives(s,c.1)
}

proof fn chain(a:Problem,b:Problem,c:Problem)
    requires c.extends(b), b.extends(a),
    ensures c.extends(a),
{
    assert forall |i:int| 0 <= i < a.base.len() implies #[trigger] c.preserves(a,i) by {
        assert(b.preserves(a,i));
        assert(c.preserves(b,i));
    }
}

spec fn recorded<H:CatalogModel>(a:&H,b:&H,c:Context,m:Members)->bool{
    &&& connectable(a,c,m) && access(b) && a.sources()==b.sources() && a.subscriptions()==b.subscriptions()
    &&& a.graph().problem==b.graph().problem && a.graph()@.rows==b.graph()@.rows && b.graph().high==a.graph().high
    &&& b.graph().connected@==a.graph().connected@.insert(c,m)
}

proof fn begin_links<H:CatalogModel>(a:&H,b:&H,c:Context,m:Members,d:Difference,k:Inventory)
    requires recorded(a,b,c,m),d==change(a,c,m),k==a.graph()@.rows[c.1.0 as int].address.1,
    ensures accepts_sources(b,c.1,k,d,27),
{
    let u=a.sources().sets;
    if d.prior!=Members::Empty{assert(a.graph().connected@.contains_key(c));}
    walk::pair(u,d.current,d.prior);
    walk::identify(u,d.current,27);
    walk::identify(u,d.prior,27);
    vstd::set_lib::lemma_len_subset(d.required(u),d.inputs(u));
}
proof fn still_receives(p:Problem,q:Problem,s:OriginId,t:InventoryId)
    requires q.extends(p),t.0<p.base.len(),p.receives(s,t),
    ensures q.receives(s,t),
{
    let h=(s,p.base[t.0 as int].address.1);
    let i=choose|i:int|0<=i<p.base.len() && p.base[i].address==h && p.outgoing(i).contains(t);
    assert(q.preserves(p,t.0 as int));
    assert(q.preserves(p,i));
}

proof fn linked_sources<H:CatalogModel>(a:&H,x:&H,b:&H,c:Context,m:Members)
    requires recorded(a,x,c,m),wired(x,b,c.1,change(a,c,m).required(a.sources().sets)),
    ensures connected(a,b,c,m),
{
    let d=change(a,c,m);
    let u=a.sources().sets;
    begin_links(a,x,c,m,d,a.graph()@.rows[c.1.0 as int].address.1);
    walk::identify(u,d.current,27);
    walk::identify(u,d.prior,27);
    vstd::set_lib::lemma_len_subset(d.required(u),d.inputs(u));
    let g=a.graph().problem@;
    let end=b.graph().problem@;
    assert forall|s:OriginId| #[trigger] d.inputs(u).contains(s) implies end.receives(s,c.1) by {
        if d.previous(u).contains(s){
            still_receives(g,end,s,c.1);
        }else{assert(d.required(u).contains(s));}
    }
    assert forall|s:OriginId| #[trigger] member(u,m,s) implies end.receives(s,c.1) by {
        assert(d.inputs(u).contains(s));
    }
    let p=a.graph().problem@;
    let q=b.graph().problem@;

    let links=b.graph().connected@;
    assert forall|k:Context| #[trigger] links.contains_key(k) implies k.1.0<q.base.len() && canonical(u,links[k]) &&
            forall|s:OriginId| #[trigger] member(u,links[k],s) ==> q.receives(s,k.1) by {
        if k!=c {
            assert forall|s:OriginId| #[trigger] member(u,links[k],s) implies q.receives(s,k.1) by {
                still_receives(p,q,s,k.1);
            }
        }
    }
}

proof fn idle<H:CatalogModel>(a:&H,t:InventoryId,ids:Set<OriginId>)
    requires access(a),a.graph().has(t),ids.is_empty(),
    ensures wired(a,a,t,ids),
{
    let p=a.graph().problem@;
    assert(p.extends(p));
}

proof fn wired_twice<H:CatalogModel>(a:&H,b:&H,c:&H,t:InventoryId,x:Set<OriginId>,y:Set<OriginId>)
    requires wired(a,b,t,x),wired(b,c,t,y),x.disjoint(y),
    ensures wired(a,c,t,x.union(y)),
{
    vstd::set_lib::lemma_set_disjoint_lens(x,y);
    let g=a.graph().problem@;
    let p=b.graph().problem@;
    let r=c.graph().problem@;
    chain(g,p,r);
    assert(p.preserves(g,t.0 as int));
    assert forall|s:OriginId| #[trigger] x.union(y).contains(s) implies r.receives(s,t) by {
        if x.contains(s){still_receives(p,r,s,t);}
    }
    assert forall|i:int,e:InventoryId|0<=i<r.base.len() && #[trigger] r.outgoing(i).contains(e) implies
            (i<g.base.len() && g.outgoing(i).contains(e)) ||
            (e==t && r.base[i].address.1==g.base[t.0 as int].address.1 && x.union(y).contains(r.base[i].address.0)) by {
        if i<p.base.len(){assert(r.preserves(p,i));}
    }
    assert forall|i:InventoryId|i.0<a.graph()@.rows.len() && a.subscriptions().watches(Fact::Inventory(i))
        && a.graph().local(i)!=c.graph().local(i) implies c.subscriptions().memo().vacant() by {
        if b.graph().local(i)!=c.graph().local(i){assert(c.subscriptions().memo().vacant());}
    }
}

proof fn one_source<H:CatalogModel>(x:&H,t:InventoryId,s:OriginId,y:&H,id:InventoryId,z:&H)
    requires access(x),x.graph().has(t),
        requested(x,y,(s,x.graph()@.rows[t.0 as int].address.1),id),z.sources()==x.sources(),
        y.graph().propagated(z.graph(),y.subscriptions(),z.subscriptions(),y.worklist(),z.worklist(),id,Input::Inspection(t)),
    ensures wired(x,z,t,set![s]),
{
    let p=x.graph().problem@;
    let q=y.graph().problem@;
    let r=z.graph().problem@;
    let k=p.base[t.0 as int].address.1;
    assert(p.represents(t.0 as int,x.graph()@.rows[t.0 as int]));
    chain(p,q,r);
    assert(q.represents(id.0 as int,y.graph()@.rows[id.0 as int]));
    assert(r.base[id.0 as int].address==(s,k));
    assert(r.represents(t.0 as int,z.graph()@.rows[t.0 as int]));
    assert forall|i:int,e:InventoryId|0<=i<r.base.len() && #[trigger] r.outgoing(i).contains(e) implies
            (i<p.base.len() && p.outgoing(i).contains(e)) ||
            (e==t && r.base[i].address.1==k && r.base[i].address.0==s) by {
        if i!=id.0 || e!=t {
            assert(q.outgoing(i).contains(e));
            if i>=p.base.len(){assert(q.outgoing(i).is_empty());}
        }
    }
    assert forall|i:InventoryId|i.0<x.graph()@.rows.len() && x.subscriptions().watches(Fact::Inventory(i))
        && x.graph().local(i)!=z.graph().local(i) implies z.subscriptions().memo().vacant() by {
        assert(y.subscriptions().watches(Fact::Inventory(i)));
        assert(x.graph().local(i)==y.graph().local(i));
        if y.graph().local(i)!=z.graph().local(i) {
            assert(wave(y.graph()@,y.subscriptions(),y.worklist()).changes(wave(z.graph()@,z.subscriptions(),z.worklist()),i));
        }
    }
}
}
