use crate::LEAF_WORDS;
verus! {
struct LinkWork {
    groups:nat,
    reads:nat,
    calls:nat,
}

impl LinkWork {
    spec fn plus(self,b:Self)->Self {
        LinkWork{groups:1+self.groups+b.groups,reads:self.reads+b.reads,calls:self.calls+b.calls}
    }

    spec fn bounded(self,u:Universe,d:Difference,depth:u32)->bool{
        &&& self.groups<=1+2*depth*d.changes(u)
        &&& self.reads<=(4*LEAF_WORDS+5)*d.changes(u)
        &&& self.calls==d.required(u).len()
    }
}

impl Visits {
    proof fn ceiling(self,u:Universe,d:Difference,h:u32)
        requires d.rank(u)<=h,costed() ==> self.bounded(u,d,d.rank(u)),
        ensures costed() ==> self.bounded(u,d,h),
    {
        let m=d.changes(u);
        let r=d.rank(u);
        assert(2*r*m<=2*h*m) by(nonlinear_arith) requires r<=h;
    }
    pub(super) closed spec fn bounded(self,u:Universe,d:Difference,depth:u32)->bool{
        self.cost@.bounded(u,d,depth)
    }
}

proof fn descend<H:CatalogModel>(a:&H,b:&H,t:InventoryId,k:Inventory,d:Difference,h:u32,part:Difference)
    requires accepts_sources(a,t,k,d,h),h>0,access(b),b.sources()==a.sources(),
        b.graph().has(t),b.graph()@.rows[t.0 as int].address.1==k,
        part.legal(a.sources().sets,(h-1) as u32),
        part.inputs(a.sources().sets).subset_of(d.inputs(a.sources().sets)),
        b.graph()@.rows.len()+part.required(a.sources().sets).len()<=
            a.graph()@.rows.len()+d.required(a.sources().sets).len(),
    ensures accepts_sources(b,t,k,part,(h-1) as u32),
{
    let u=a.sources().sets;
    walk::identify(u,part.current,27);
    walk::identify(u,part.prior,27);
}

proof fn reunite<H:CatalogModel>(a:&H,b:&H,c:&H,t:InventoryId,d:Difference,h:u32,l:Difference,r:Difference,x:Visits,y:Visits)
    requires d.planned(a.sources().sets,h,Step::Split(l,r)),
        wired(a,b,t,l.required(a.sources().sets)),wired(b,c,t,r.required(a.sources().sets)),
        costed() ==> x.bounded(a.sources().sets,l,l.rank(a.sources().sets)) && y.bounded(a.sources().sets,r,r.rank(a.sources().sets)),
    ensures wired(a,c,t,d.required(a.sources().sets)),
        costed() ==> x.cost@.plus(y.cost@).bounded(a.sources().sets,d,h),
{
    let u=a.sources().sets;
    wired_twice(a,b,c,t,l.required(u),r.required(u));
    x.ceiling(u,l,(h-1) as u32);
    y.ceiling(u,r,(h-1) as u32);
    let xl=l.changes(u);
    let yr=r.changes(u);
    let n=d.changes(u);
    let i=(h-1) as u32;
    assert(1+(1+2*i*xl)+(1+2*i*yr)<=1+2*h*n) by(nonlinear_arith)
        requires n==xl+yr,n>0,i+1==h;
    let cost=(4*LEAF_WORDS+5);
    assert(cost*xl+cost*yr==cost*n) by(nonlinear_arith) requires n==xl+yr;
}

spec fn scanning<H:CatalogModel>(a:&H,b:&H,t:InventoryId,d:Difference,w:Walk,v:Walk,rest:Set<OriginId>,n:nat)->bool{
    let u=a.sources().sets;
    let all=d.required(u);
    let sent=all.difference(rest);
    &&& rest.subset_of(all) && sent.len()==n && n+rest.len()==all.len()
    &&& wired(a,b,t,sent)
    &&& w.ready(u) && v.ready(u)
    &&& forall|s:OriginId| #[trigger] w.added(v,u,s)==rest.contains(s)
    &&& w.paid(v,u)<=2*width(u,d.current)+width(u,d.prior)+1+n
}

proof fn initial<H:CatalogModel>(a:&H,t:InventoryId,k:Inventory,d:Difference,h:u32,w:Walk,v:Walk)
    requires accepts_sources(a,t,k,d,h),w.starts(a.sources().sets,d.current),v.starts(a.sources().sets,d.prior),
    ensures scanning(a,a,t,d,w,v,d.required(a.sources().sets),0),
{
    let u=a.sources().sets;
    walk::identify(u,d.current,27);
    walk::identify(u,d.prior,27);
    w.budget(v,u);
    let all=d.required(u);
    assert(all.difference(all) =~= Set::<OriginId>::empty());
    idle(a,t,all.difference(all));
    assert forall|s:OriginId| #[trigger] w.added(v,u,s)==all.contains(s) by{
        assert(d.inputs(u).contains(s)==member(u,d.current,s));
        assert(d.previous(u).contains(s)==member(u,d.prior,s));
    }
}

proof fn available<H:CatalogModel>(a:&H,b:&H,t:InventoryId,k:Inventory,d:Difference,h:u32,w:Walk,v:Walk,rest:Set<OriginId>,n:nat,s:OriginId)
    requires accepts_sources(a,t,k,d,h),scanning(a,b,t,d,w,v,rest,n),w.added(v,a.sources().sets,s),
    ensures b.graph().room(),s.0<b.sources().objects.len(),rest.contains(s),rest.remove(s).len()<rest.len(),
{}

proof fn attached<H:CatalogModel>(a:&H,t:InventoryId,k:Inventory,d:Difference,h:u32,x:&H,w:Walk,v:Walk,s:OriginId,y:&H,id:InventoryId,z:&H,
        nw:Walk,nv:Walk,rest:Set<OriginId>,n:nat)
    requires accepts_sources(a,t,k,d,h),scanning(a,x,t,d,w,v,rest,n),w.advanced(v,nw,nv,a.sources().sets,Some(s)),
        requested(x,y,(s,k),id),z.sources()==x.sources(),
        y.graph().propagated(z.graph(),y.subscriptions(),z.subscriptions(),y.worklist(),z.worklist(),id,Input::Inspection(t)),
    ensures scanning(a,z,t,d,nw,nv,rest.remove(s),n+1),
{
    let u=a.sources().sets;
    let all=d.required(u);
    let sent=all.difference(rest);
    one_source(x,t,s,y,id,z);
    wired_twice(a,x,z,t,sent,set![s]);
    assert(all.difference(rest.remove(s)) =~= sent.insert(s));
    assert(sent.union(set![s]) =~= sent.insert(s));
}

proof fn finished_scan<H:CatalogModel>(a:&H,b:&H,t:InventoryId,d:Difference,h:u32,w:Walk,v:Walk,nw:Walk,nv:Walk,rest:Set<OriginId>,n:nat)
    requires scanning(a,b,t,d,w,v,rest,n),w.advanced(v,nw,nv,a.sources().sets,None),
        d.planned(a.sources().sets,h,Step::Scan),
    ensures wired(a,b,t,d.required(a.sources().sets)),
        costed() ==> (LinkWork{groups:1,reads:nw.probes()+nv.probes(),calls:n}).bounded(a.sources().sets,d,h),
{
    let u=a.sources().sets;
    assert(rest =~= Set::<OriginId>::empty()) by {
        assert forall|p:OriginId| !rest.contains(p) by {assert(!w.added(v,u,p));}
    }
    assert(d.required(u).difference(rest) =~= d.required(u));
    nw.budget(nv,u);
    if !costed(){return;}
    let m=d.changes(u);
    let size=LEAF_WORDS;
    assert(4*size+2+3*m<=(4*size+5)*m) by(nonlinear_arith)
        requires m>0;
}
}
