use crate::LEAF_WORDS;
verus! {
// Step::Split has one successor for each value of the branching bit.
const BRANCHES:usize=2;
struct Traversal { checks:nat, regions:nat, current:nat, prior:nat }

impl Traversal {
    spec fn plus(self,b:Self)->Self {
        Traversal{checks:self.checks+b.checks,regions:self.regions+b.regions,current:self.current+b.current,prior:self.prior+b.prior}
    }

    proof fn combine(self,b:Self,n:nat,a:nat,r:nat,x:nat,y:nat,h:u32)
        requires self.within(n,h,a,r),b.within(1,h,x,y),
        ensures self.plus(b).within(n+1,h,a+x,r+y),
    {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add((BRANCHES*h) as int,(a+r) as int,(x+y) as int);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(LEAF_WORDS as int,(a+r) as int,(x+y) as int);
    }

    spec fn within(self,roots:nat,height:u32,added:nat,removed:nat)->bool {
        let changes=added+removed;
        &&& self.checks<=roots
        &&& self.regions<=roots+BRANCHES*height*changes
        &&& self.current<=LEAF_WORDS*changes+added+changes
        &&& self.prior<=LEAF_WORDS*changes+removed+changes
    }
}

impl Visits {
    spec fn counts(self)->Traversal {
        Traversal{checks:self.checks.probes(),regions:self.regions.probes(),current:self.current.probes(),prior:self.prior.probes()}
    }

    proof fn ceiling(self,u:Universe,d:Difference,h:u32)
        requires d.rank(u)<=h,costed() ==> self.bounded(u,d,d.rank(u)),
        ensures costed() ==> self.bounded(u,d,h),
    {
        let m=d.changes(u);
        let r=d.rank(u);
        assert(BRANCHES*r*m<=BRANCHES*h*m) by(nonlinear_arith) requires r<=h;
    }
    pub(super) closed spec fn bounded(self,u:Universe,d:Difference,depth:u32)->bool{
        self.checks.probes()==d.comparison(u) && self.counts().within(1,depth,d.required(u).len(),d.removed(u).len())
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
{}

proof fn reunite<H:CatalogModel>(a:&H,b:&H,c:&H,t:InventoryId,d:Difference,h:u32,l:Difference,r:Difference,x:Visits,y:Visits)
    requires d.planned(a.sources().sets,h,Step::Split(l,r)),
        wired(a,b,t,l.required(a.sources().sets)),wired(b,c,t,r.required(a.sources().sets)),
        costed() ==> x.bounded(a.sources().sets,l,l.rank(a.sources().sets)) && y.bounded(a.sources().sets,r,r.rank(a.sources().sets)),
    ensures wired(a,c,t,d.required(a.sources().sets)),
        costed() ==> ({
            let u=a.sources().sets;
            let (f,g)=(x.counts(),y.counts());
            Traversal{checks:d.comparison(u)+f.checks+g.checks,regions:1+f.regions+g.regions,current:f.current+g.current,prior:f.prior+g.prior}
                .within(1,h,d.required(u).len(),d.removed(u).len())
        }),
{
    let u=a.sources().sets;
    wired_twice(a,b,c,t,l.required(u),r.required(u));
    if !costed(){return;}
    x.ceiling(u,l,(h-1) as u32);
    y.ceiling(u,r,(h-1) as u32);
    let i=(h-1) as u32;
    x.counts().combine(y.counts(),1,l.required(u).len(),l.removed(u).len(),r.required(u).len(),r.removed(u).len(),i);
    let n=d.changes(u);
    assert(BRANCHES+BRANCHES*i*n<=BRANCHES*h*n) by(nonlinear_arith) requires n>0,i+1==h;
}

spec fn remaining(d:Difference,w:Walk,v:Walk,u:Universe)->Set<OriginId> {
    d.required(u).filter(|s:OriginId|w.added(v,u,s))
}

spec fn scanning<H:CatalogModel>(a:&H,b:&H,t:InventoryId,d:Difference,w:Walk,v:Walk)->bool{
    let u=a.sources().sets;
    let all=d.required(u);
    let rest=remaining(d,w,v,u);
    let sent=all.difference(rest);
    &&& rest.subset_of(all) && sent.len()+rest.len()==all.len()
    &&& wired(a,b,t,sent)
    &&& w.ready(u) && v.ready(u)
    &&& forall|s:OriginId| #[trigger] w.added(v,u,s)==rest.contains(s)
    &&& w.probes()+w.scans(u)<=width(u,d.current)
    &&& costed() ==> v.probes()+v.tail(u)<=width(u,d.prior)+(d.prior is Set) as nat
}

proof fn initial<H:CatalogModel>(a:&H,t:InventoryId,k:Inventory,d:Difference,h:u32,w:Walk,v:Walk)
    requires accepts_sources(a,t,k,d,h),w.starts(a.sources().sets,d.current),v.starts(a.sources().sets,d.prior),
    ensures scanning(a,a,t,d,w,v),remaining(d,w,v,a.sources().sets)==d.required(a.sources().sets),
{
    let u=a.sources().sets;
    let all=d.required(u);
    assert(all.difference(all) =~= Set::<OriginId>::empty());
    assert(remaining(d,w,v,u) =~= all);
}

proof fn available<H:CatalogModel>(a:&H,b:&H,t:InventoryId,k:Inventory,d:Difference,h:u32,w:Walk,v:Walk,s:OriginId)
    requires accepts_sources(a,t,k,d,h),scanning(a,b,t,d,w,v),w.added(v,a.sources().sets,s),
    ensures b.graph().room(),s.0<b.sources().objects.len(),
{}

#[verifier::spinoff_prover]
proof fn attached<H:CatalogModel>(a:&H,t:InventoryId,k:Inventory,d:Difference,h:u32,x:&H,w:Walk,v:Walk,s:OriginId,y:&H,id:InventoryId,z:&H,
        nw:Walk,nv:Walk)
    requires accepts_sources(a,t,k,d,h),scanning(a,x,t,d,w,v),w.advanced(v,nw,nv,a.sources().sets,Some(s)),
        requested(x,y,(s,k),id),z.sources()==x.sources(),
        y.graph().propagated(z.graph(),y.subscriptions(),z.subscriptions(),y.worklist(),z.worklist(),id,Input::Inspection(t)),
    ensures scanning(a,z,t,d,nw,nv),
        remaining(d,nw,nv,a.sources().sets).len()+1==remaining(d,w,v,a.sources().sets).len(),
{
    let u=a.sources().sets;
    let all=d.required(u);
    let rest=remaining(d,w,v,u);
    let sent=all.difference(rest);
    assert(wired(x,z,t,set![s]));
    wired_twice(a,x,z,t,sent,set![s]);
    assert(remaining(d,nw,nv,u) =~= rest.remove(s));
    assert(all.difference(rest.remove(s)) =~= sent.insert(s));
    assert(sent.union(set![s]) =~= sent.insert(s));
}

proof fn finished_scan<H:CatalogModel>(a:&H,b:&H,t:InventoryId,d:Difference,h:u32,w:Walk,v:Walk,nw:Walk,nv:Walk)
    requires scanning(a,b,t,d,w,v),w.advanced(v,nw,nv,a.sources().sets,None),
        d.planned(a.sources().sets,h,Step::Scan),
    ensures wired(a,b,t,d.required(a.sources().sets)),remaining(d,w,v,a.sources().sets).is_empty(),
        costed() ==> ({
            let u=a.sources().sets;
            Traversal{checks:d.comparison(u),regions:1,current:nw.probes(),prior:nv.probes()}.within(1,h,d.required(u).len(),d.removed(u).len())
        }),
{
    let u=a.sources().sets;
    let rest=remaining(d,w,v,u);
    assert(rest =~= Set::<OriginId>::empty()) by {
        assert forall|p:OriginId| !rest.contains(p) by {assert(!w.added(v,u,p));}
    }
    assert(d.required(u).difference(rest) =~= d.required(u));
}
}
