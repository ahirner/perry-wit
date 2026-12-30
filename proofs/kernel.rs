verus! {
use vstd::std_specs::hash::hash_map_inv;
type Code=Seq<Summary>;
impl Kernel {
    pub(super) closed spec fn ready(self,c:Code,t:&TypeTable)->bool {
        self.frames.roots() && self.frames.wired(c) && hash_map_inv(&self.frames.homes) &&
        self.rows.start(t) && self.rows.ready@==ISet::empty() && self.rows.watchers()==ISet::empty() && usable(c,t)
    }
}
type Site = (u32,usize);
type EntryView = (TemplateId,Seq<Option<crate::Ty>>);
impl Kernel {
    spec fn formal(self, owner:u32, reg:u32) -> Option<crate::Ty> {
        match self.rows.at(InstanceId(owner).at(reg)) {
            crate::index::Evidence::One(v) => Some(v.ty),
            _ => None,
        }
    }

    spec fn request(self,d:Dispatch,s:Site) -> Option<EntryView> {
        let (i,j)=s;
        let b=d.summary(i as int);
        let a=b.calls@[j as int];
        match self.rows.target(d.types,InstanceId(i),b.calls@[j as int]) {
            None=>None,
            Some(k)=>Some((k,Seq::new(d.code@[k.0 as int].arity as nat,|r:int|{
                let args=a.actuals(d.code@[k.0 as int]);
                if r<args.len() { self.formal(i,args[r]) }
                else if a.spread.is_some() { None } else { Some(crate::Ty::VOID) }})))
        }
    }

    spec fn issued_body(self,d:Dispatch,s:Site) -> Option<EntryView> {
        let (i,j)=s;
        if !d.assigned(i,j) {None} else {
            let call=d.at(i as int,j as int);
            Some((call.template,Seq::new(call.body.arity as nat,|r:int|
                match call.position(r as usize).1 {
                    crate::agenda::Actual::Value(k)=>self.formal(call.caller.0,k),
                    crate::agenda::Actual::Omitted=>Some(crate::Ty::VOID),
                    crate::agenda::Actual::Spread(..)=>None,
                })))
        }
    }

    proof fn admission(self,d:Dispatch)
        requires d.frames==&self.frames,d.ready(),self.frames.wired(d.code@),self.current(d.code@,d.types),
            self.rows.ready@==ISet::empty(),
            forall |i:u32,j:usize| self.frames.valid_site(d.code@,i as int,j as int) &&
                self.frames.edges@.contains_key((i,j)) ==> #[trigger] d.assigned(i,j)
        ensures self.rows.certified(&d),self.observations(d,d.resolved()).exact()
    {
        assert forall |s:Site| #![trigger self.frames.edges@.contains_key(s)] #![trigger self.issued_body(d,s)] self.frames.valid_site(d.code@,s.0 as int,s.1 as int)
            implies self.issued_body(d,s)==self.request(d,s) &&
                (self.request(d,s).is_some()==d.assigned(s.0,s.1)) &&
                (d.assigned(s.0,s.1) ==> self.rows.linked(&d,s.0,s.1)) by {
            let (i,j)=s;
            let r=Reader::call(InstanceId(i),j);
            assert(task(r,d.code@,self.frames.items@));
            assert(self.decided(d.code@,d.types,r));
            if d.assigned(i,j) {
                assert(self.issued(r)==Some(d.at(i as int,j as int).template));
                assert(self.issued_body(d,s).unwrap().1 =~= self.request(d,s).unwrap().1);
            }
        }
        let batch=self.observations(d,d.resolved());
        assert forall |s:Site| #[trigger] batch.sites.contains(s) implies (batch.issued)(s)==(batch.required)(s) &&
            (d.resolved() ==> (batch.required)(s).is_some()) by {
            assert(self.issued_body(d,s)==self.request(d,s));
            if d.resolved() {assert(d.assigned(s.0,s.1));}
        }
        if !d.resolved() {
            let (i,j)=choose |i:u32,j:usize| self.frames.valid_site(d.code@,i as int,j as int) && !d.assigned(i,j);
            assert(self.issued_body(d,(i,j)) is None);
            assert(batch.sites.contains((i,j)) && (batch.required)((i,j)) is None);
        }
        assert(batch.exact());
    }

    pub(super) closed spec fn independent<I:Interner>(self,code:&[Summary],types:&TypeTable,roots:usize,out:Option<Bodies>) -> bool {
        let d=Dispatch { frames:&self.frames,code,types };
        d.ready() && self.observations(d,out is Some).exact() && (out matches Some(v) ==> {
            let e=crate::transfer::Emission { frames:&v,code,types };
            &&& e.ready() && v.compact()
            &&& exists |r:Transfer| r.history()==self.rows.history() && #[trigger] r.handoff::<I>(&d,v,roots)
        })
    }
    spec fn observations(self,d:Dispatch,accepted:bool)->crate::requests::Calls<Site,EntryView> {
        crate::requests::Calls {
            sites:ISet::new(|s:Site| self.frames.valid_site(d.code@,s.0 as int,s.1 as int)),
            required:|s:Site|self.request(d,s),
            issued:|s:Site|self.issued_body(d,s),
            accepted,
        }

    }
}

use crate::{fact::Facts,law::generated};
spec fn defined(c:Code)->bool {forall |k:int| 0<=k<c.len() ==> (#[trigger] c[k]).defined()}
spec fn jobs(i:InstanceId,n:nat)->ISet<Reader> { ISet::new(|r:Reader|r.0==i && r.2==Topic::Call && r.1<n) }
impl Kernel {
    spec fn seeded(self,h:Self,a:Tables,b:Tables,cell:Application,c:Code,t:&TypeTable)->bool {
        let i=a.cells@.len() as int;
        let id=InstanceId(i as u32);
        let k=self.frames.items@[i];
        let s=c[k.0 as int];
        &&& b.module==a.module && b.cells@==a.cells@.push(cell) && b.store==a.store && b.args==a.args && b.memo==a.memo && b.created==a.created
        &&& hash_map_inv(&b.members) && b.members@==a.members@.insert((cell.group,k.0),id)
        &&& self.rows.pending()==h.rows.pending().union(jobs(id,s.calls@.len())).union(loads(id,s,s.links@.len()))
        &&& generated(h.agenda@,self.agenda@,|z:Facts|instance(s,t,id,cell.group,z))
    }
}
#[verifier::opaque]
spec fn instance(s:Summary,t:&TypeTable,id:InstanceId,group:usize,z:Facts)->bool {
    s.instantiated(id,s.effects@.len(),z) && s.linked(id,OriginId::module(group),s.links@.len(),z)
            && ((s.contract matches Some(w) && t.form(w.result) matches TyKind::Fixed(Aggregate::Array(_))) ==>
                z.contains(Fact::Consume((id.env())(Place::Result),Use::Select(Key::Fixed(Property::Element),Part::Data,Port::Read(id.at((u32::MAX-5) as u32))))))
}
spec fn entered(a:Tables,b:Tables,id:InstanceId,t:&TypeTable,s:Summary,key:Interface,x:Seq<OriginId>,q:Facts,z:Facts)->bool {
    if id.0<a.cells@.len() {q==z && a==b}
    else {
        let vs=b.cells@[id.0 as int].names.objects@;
        &&& id.0==a.cells@.len() && vs.len()==x.len()+1 && renamed(a.store,b.store,x,vs,id)
        &&& exists |y:Facts| #[trigger] key.sent(id,None,vs,b.store,q,y) &&
            generated(y,z,|w:Facts|instance(s,t,id,id.0 as usize,w))
    }
}

type Templates=Seq<TemplateId>;
type Roots=Seq<(u32,Slot)>;
type Cache=(u32,usize,usize);
type Memos=Map<Cache,Vec<(Interface,InstanceId)>>;
spec fn binding(b:Summary,j:int)->bool {
    0<=j<b.links@.len() && b.links@[j].read && b.links@[j].address is Module
}
spec fn loads(i:InstanceId,b:Summary,n:nat)->ISet<Reader> {
    ISet::new(|r:Reader|r.0==i && i.0>0 && r.2==Topic::Binding && r.1<n && binding(b,r.1 as int))
}
spec fn task(r:Reader,c:Code,ids:Templates)->bool {
    let i=r.0.0 as int;
    let b=c[ids[i].0 as int];
    i<ids.len() && match r.2 {
        Topic::Call=>r.1<b.calls@.len(),
        Topic::Binding=>r.0.0>0 && binding(b,r.1 as int)
    }
}
spec fn usable(c:Code,t:&TypeTable)->bool {
    defined(c) && forall |i:int,j:int| 0<=i<c.len() && 0<=j<c[i].calls@.len() ==>
        (match (#[trigger] c[i].calls@[j]).callee {
            crate::body::Callee::Direct(id) => id.0<c.len(),
            crate::body::Callee::Member{builtin,property,..} => builtin.0<c.len() && property.0<c.len(),
            crate::body::Callee::Callback => true,
        })
}
impl Application {
    spec fn width(self)->nat {if self.formals==0 {0} else {(self.formals-1) as nat}}
    spec fn lower(self)->int {self.limit-self.width()}
    spec fn legal(self,c:Code,ids:Templates)->bool {
        &&& self.group<ids.len()
        &&& self.formals<=self.names.objects@.len() && self.names.valid()
    }
}
impl Module {
    spec fn valid(self,n:nat)->bool {
        &&& hash_map_inv(&self.images) && hash_map_inv(&self.source)
        &&& forall |v:(u32,u32)| #[trigger] self.source@.contains_key(v) ==> v.0==u32::MAX && v.1<n
        &&& forall |k:(usize,u32,u32)| self.images@.contains_key(k) ==>
            self.source@.get((#[trigger] self.images@[k]).0)==Some(OriginId((k.1,k.2)))
    }
    spec fn names(self,s:Store,c:Seq<Application>,g:usize,root:OriginId,v:OriginId)->bool {
        if g==0 {v==root} else {
            s.knows(root) && (s.home(root) matches Some(home) && if home.0.0<c.len() && c[home.0.0 as int].group==g { v==home }
            else { self.images@.get((g,root.0.0,root.0.1))==Some(v) })
        }
    }
    spec fn extends(self,z:Self)->bool {
        self.images@.submap_of(z.images@) && self.source@.submap_of(z.source@)
    }
}
struct Read {
    data:Interface, from:Names, to:Seq<OriginId>, posted:Facts,
}
impl Read {
    spec fn transfers(self,a:Tables,b:Tables,r:Reader,link:crate::body::Link,h:Transfer,t:Transfer,q:Facts,z:Facts)->bool {
        let i=r.0.0 as int;
        let x=self.from.objects@;
        &&& link.address matches crate::body::Address::Module(id) &&
            (self.data.captures(t,self.from,seq![(link.local,Slot::module_input(id))],0,r) &&
             Interface::dependencies(h,t,self.from,seq![(link.local,Slot::module_input(id))],0,r))
        &&& self.data.rooted(x.len()) && self.to.len()==x.len()
        &&& forall |j:int| 0<=j<x.len() ==> b.module.names(b.store,b.cells@,a.cells@[i].group,x[j],#[trigger] self.to[j])
        &&& self.data.sent(r.0,None,self.to,b.store,q,self.posted)
        &&& z==if x.len()==0 {self.posted} else {
            self.posted.insert(Fact::Consume(r.0.at(link.local),Use::Copy((r.0.env())(Place::Outside))))
        }
    }
}
impl Tables {
    spec fn partition(self)->bool {Self::ranges(self.cells@,self.store.source@.len())}
    #[verifier::opaque]
    spec fn ranges(v:Seq<Application>,n:nat)->bool {
        &&& forall |i:int| 0<=i<v.len() ==> {
            let c=#[trigger] v[i];
            &&& 0<=c.lower() && c.limit<=n
            &&& forall |k:int| 0<=k<c.width() ==> (#[trigger] c.names.objects@[k]).0.0==u32::MAX && c.names.objects@[k].0.1==c.lower()+k
        }
        &&& forall |i:int,j:int| 0<=i<j<v.len() ==> (#[trigger] v[i]).limit<=(#[trigger] v[j]).lower()
    }
    proof fn revision(self,z:Self,i:int)
        requires self.partition(),0<=i<self.cells@.len()==z.cells@.len(),self.store.source@.len()<=z.store.source@.len(),
            self.cells@[i].formals<=self.cells@[i].names.objects@.len(),
            self.cells@[i].names.objects@.is_prefix_of(z.cells@[i].names.objects@),
            z.cells@==self.cells@.update(i,Application{names:z.cells@[i].names,..self.cells@[i]}),
        ensures z.partition()
    {
        reveal(Tables::ranges);
        let x=self.cells@[i];
        let y=z.cells@[i];
        assert forall |k:int| 0<=k<y.width() implies
            (#[trigger] y.names.objects@[k]).0.0==u32::MAX && y.names.objects@[k].0.1==y.lower()+k by {
            assert(x.names.objects@[k]==y.names.objects@[k]);
        }
    }
    spec fn uses(self,t:TemplateId,n:nat,q:Interface,i:InstanceId)->bool {
        let k=(t.0,n as usize,q.0@.len() as usize);
        self.memo@.contains_key(k) && exists |j:int| 0<=j<self.memo@[k]@.len() && {
            let p=#[trigger] self.memo@[k]@[j];p.0.0@==q.0@ && p.1==i
        }
    }
    spec fn has(self,t:TemplateId,n:nat,q:Interface)->bool {
        exists |i:InstanceId| #[trigger] self.uses(t,n,q,i)
    }
    spec fn valid(self,c:Code,ids:Templates)->bool {
        let n=self.cells@.len();
        &&& self.partition() && n<=ids.len() && self.store.valid() && self.module.valid(self.store.source@.len())
        &&& self.separate() && hash_map_inv(&self.memo) && hash_map_inv(&self.members)
        &&& forall |i:int| 0<=i<n ==> (#[trigger] self.cells@[i]).legal(c,ids)
        &&& forall |k:(usize,u32)| self.members@.contains_key(k) ==> {
            let i=(#[trigger] self.members@[k]).0 as int;
            i<n && ids[i].0==k.1 && self.cells@[i].group==k.0
        }
        &&& forall |k:Cache,j:int| self.memo@.contains_key(k) && 0<=j<self.memo@[k]@.len() ==> {
            let (q,x)=#[trigger] self.memo@[k]@[j];
            let i=x.0 as int;
            i<n && ids[i].0==k.0 && self.cells@[i].formals==k.1+1 && q.0@.len()==k.2
        }
    }
}
impl Kernel {
    spec fn issued(self,r:Reader)->Option<TemplateId> {
        match self.frames.edges@.get((r.0.0,r.1)) {
            None=>None,
            Some(e)=>Some(self.frames.items@[e.target.0 as int]),
        }
    }
    spec fn decided(self,c:Code,t:&TypeTable,r:Reader)->bool {
        let b=c[self.frames.items@[r.0.0 as int].0 as int];
        if r.2==Topic::Binding {
            b.links@[r.1 as int].address matches crate::body::Address::Module(id) &&
                self.rows.listens(crate::index::Node::Slot(Slot::module_input(id)),r)
        } else {
        let call=b.calls@[r.1 as int];
        self.issued(r)==self.rows.target(t,r.0,call) &&
        (call.callee !is Direct ==> self.rows.listens(crate::index::Node::Slot(r.0.at(call.arguments@[0])),r))
        }
    }
    spec fn current(self,c:Code,t:&TypeTable)->bool {
        forall |r:Reader| #[trigger] task(r,c,self.frames.items@) ==> self.rows.ready@.contains(r) || self.decided(c,t,r)
    }
    proof fn replay(self,z:Self,c:Code,t:&TypeTable)
        requires self.current(c,t),self.frames==z.frames,self.rows.informs(z.rows)
        ensures z.current(c,t)
    {
        assert forall |r:Reader| #[trigger] task(r,c,z.frames.items@) && !z.rows.ready@.contains(r)
            implies z.decided(c,t,r) by {
            assert(self.decided(c,t,r));
            let x=c[self.frames.items@[r.0.0 as int].0 as int].calls@[r.1 as int];
            if r.2==Topic::Call && x.callee !is Direct {
                let i=r.0.at(x.arguments@[0]);
                assert(self.rows.listens(crate::index::Node::Slot(i),r));
                assert(z.rows.at(i)==self.rows.at(i));
            }
        }
    }
    proof fn advance(self,z:Self,h:Self,r:Reader,c:Code,t:&TypeTable)
        requires self.current(c,t),self.rows.scheduled(h.rows,Some(r)),h.frames==self.frames,
            h.progress(z,r,c),z.decided(c,t,r),h.frames.wired(c),z.frames.wired(c)
        ensures z.current(c,t)
    {
        assert forall |s:Reader| #[trigger] task(s,c,z.frames.items@) && !z.rows.ready@.contains(s)
            implies z.decided(c,t,s) by {
            if s!=r && s.2==Topic::Binding {
                assert(s.0.0<self.frames.items@.len());
                let b=c[self.frames.items@[s.0.0 as int].0 as int];
                assert(task(s,c,self.frames.items@));
                assert(self.decided(c,t,s));
                if let crate::body::Address::Module(id)=b.links@[s.1 as int].address {
                    let n=crate::index::Node::Slot(Slot::module_input(id));
                    assert(h.rows.watchers().contains((n,s)));
                    assert(z.rows.watchers().contains((n,s)));
                }
            }
            if s!=r && s.2==Topic::Call {
                let i=s.0.0 as int;
                assert(i<self.frames.items@.len());
                assert(self.frames.items@[i]==z.frames.items@[i]);
                assert(task(s,c,self.frames.items@));
                assert(self.decided(c,t,s));
                let k=(s.0.0,s.1);
                assert(self.frames.edges@.get(k)==z.frames.edges@.get(k));
                if self.frames.edges@.contains_key(k) {
                    let j=self.frames.edges@[k].target.0 as int;
                    assert(j<self.frames.items@.len() && self.frames.items@[j]==z.frames.items@[j]);
                }
                let x=c[self.frames.items@[i].0 as int].calls@[s.1 as int];
                if x.callee !is Direct {
                    let n=crate::index::Node::Slot(s.0.at(x.arguments@[0]));
                    assert(h.rows.watchers().contains((n,s)));
                    assert(z.rows.watchers().contains((n,s)));
                }
            }
        }
    }
    spec fn grows(self,z:Self,c:Code)->bool {
        let n=self.frames.items@.len();
        let m=z.frames.items@.len();
        &&& self.frames.items@.is_prefix_of(z.frames.items@)
        &&& z.rows.history()==self.rows.history()
        &&& m==n ==> z.rows.ready==self.rows.ready
        &&& forall |s:Reader| #[trigger] z.rows.ready@.contains(s) <==>
            self.rows.ready@.contains(s) || n<=s.0.0 && task(s,c,z.frames.items@)
    }
    spec fn progress(self,z:Self,r:Reader,c:Code)->bool {
        &&& self.grows(z,c)
        &&& forall |s:Site| (r.2==Topic::Binding || s!=(r.0.0,r.1)) ==>
            #[trigger] z.frames.edges@.get(s)==self.frames.edges@.get(s)
        &&& self.rows.watchers()<=z.rows.watchers()
    }
    spec fn run(self,c:Code,t:&TypeTable,b:Tables)->bool {
        let ids=self.frames.items@;
        &&& self.frames.wired(c) && hash_map_inv(&self.frames.homes)
        &&& self.rows.start(t) && b.valid(c,ids) && b.bound(self.frames)
        &&& forall |r:Reader| #[trigger] self.rows.ready@.contains(r) ==> task(r,c,ids)
        &&& forall |r:Reader,n:crate::index::Node| #[trigger] crate::transfer::listeners(self.rows.readers@).contains((n,r)) ==> task(r,c,ids)
    }
}
}

verus! {
#[verifier::inline]
spec fn renamed(a:Store,b:Store,x:Seq<OriginId>,y:Seq<OriginId>,id:InstanceId)->bool {
    forall |i:int| 0<=i<y.len() ==> {
        let o=#[trigger] y[i];
        if i==x.len() {o==OriginId::module(id.0 as usize)}
        else { o.0.0==u32::MAX && o.0.1==a.source@.len()+i && !a.knows(o) && b.knows(o) && b.knows(x[i]) && b.source@[o.0.1 as int]==x[i] && b.home(o)==b.home(x[i]) }
    }
}
}

verus! {
spec fn connects(id:InstanceId,a:Roots,out:Seq<Slot>,n:int,k:int,z:Facts)->bool {
    &&& forall |j:int| 0<=j<n ==> {
        let (r,x)=#[trigger] a[j];
        z.contains(Fact::Consume(x,Use::Copy(id.at(r))))
    }
    &&& forall |j:int| 0<=j<k ==> z.contains(Fact::Consume(id.ports()[j].1,Use::Copy(#[trigger] out[j])))
}
type Allocation=(u32,usize,usize);
type Fresh=Map<Allocation,OriginId>;
impl Tables {
    spec fn separate(self)->bool {
        let m=self.created@;
        &&& hash_map_inv(&self.created) && m.is_injective()
        &&& forall |k:Allocation| m.contains_key(k) ==> (#[trigger] m[k]).0.0==u32::MAX && self.store.knows(m[k])
    }
}
spec fn points(s:Store,v:OriginId,o:OriginId)->bool {
    v.0.0==u32::MAX && s.knows(v) && s.source@[v.0.1 as int]==o
}
spec fn relayed(s:Store,m:Fresh,r:Reader,c:Application,a:Module,start:int,end:int)->bool {
    forall |i:int| start<=i<end ==> {
        let k=(r.0.0,r.1,(i-c.formals) as usize);
        let o=#[trigger] c.names.objects@[i];
        !a.source@.contains_key(o.0) && m.contains_key(k) ==> points(s,m[k],o)
    }
}
spec fn binds(x:Seq<OriginId>,m:Fresh,g:usize,r:Reader,from:Seq<OriginId>,a:Module,b:Module,s:Store,c:Seq<Application>,y:Seq<OriginId>)->bool {
    let args=x.push(OriginId::module(g));
    &&& args.is_prefix_of(y) && a.extends(b)
    &&& forall |j:int| args.len()<=j<y.len() ==> {
        let v=#[trigger] y[j];
        match a.source@.get(from[j].0) {
            Some(root)=>b.names(s,c,g,root,v),
            None=>m.get((r.0.0,r.1,(j-args.len()) as usize))==Some(v)
                && points(s,v,from[j]) && s.same_producer(v,from[j]),
        }
    }
}
struct ApplicationStep {
    key:Interface, names:Names, entered:Tables, q:Facts,
    reply:Interface, exits:[Slot;3], actual:Seq<OriginId>,
}
impl Tables {
    spec fn bound(self,f:Frames)->bool {
        forall |s:Site| f.edges@.contains_key(s) ==> {
            let e=#[trigger] f.edges@[s];
            e.target.0<self.cells@.len() && (e.inputs@.len()>0 ==> e.inputs@.len()==self.cells@[e.target.0 as int].width())
        }
    }
    spec fn scanned(f:Frames,c:Code,x:Seq<u32>,i:u32,n:int)->ISet<Site>{
        ISet::new(|s:Site|f.graph(c).site(s) && (x.contains(s.0) || (s.0==i && s.1<n)))
    }
    spec fn bound_sites(f:Frames,sites:ISet<Site>)->ISet<Site> {
        ISet::new(|s:Site|sites.contains(s) && f.edges@.contains_key(s) && f.edges@[s].inputs@.len()>0)
    }
    spec fn frontier(self,f:Frames,c:Code,r:usize,x:Seq<bool>,q:Seq<u32>,scanned:ISet<Site>,ok:bool,v:Seq<OriginId>)->bool {
        &&& x.len()==f.items@.len() && v.len()==self.store.source@.len() && q.no_duplicates()
        &&& forall |j:int| 0<=j<q.len() ==> #[trigger] q[j]<x.len()
        &&& forall |i:u32| i<x.len() ==> (#[trigger] q.contains(i) == x[i as int])
        &&& forall |i:u32| i<r ==> #[trigger] x[i as int]
        &&& forall |i:u32| i<x.len() && #[trigger] x[i as int] ==> f.graph(c).necessary(r,i)
        &&& forall |s:Site| #[trigger] scanned.contains(s) && f.edges@.contains_key(s)
            ==> x[f.edges@[s].target.0 as int]
        &&& ok == scanned.subset_of(f.edges@.dom())
        &&& self.selected(f,Self::bound_sites(f,scanned),v)
    }
    spec fn row(self,f:Frames,s:Site)->Application { self.cells@[f.edges@[s].target.0 as int] }
    spec fn exposed(self,f:Frames,sites:ISet<Site>,k:int)->bool {
        exists |s:Site| #[trigger] sites.contains(s) && self.row(f,s).lower()<=k<self.row(f,s).limit
    }
    spec fn image(self,f:Frames,sites:ISet<Site>,i:u32)->ISet<Seq<OriginId>> {
        ISet::new(|x:Seq<OriginId>| exists |s:Site| #[trigger] sites.contains(s)
            && f.edges@[s].target.0==i && f.edges@[s].inputs@==x)
    }
    #[verifier::opaque]
    spec fn selected(self,f:Frames,m:ISet<Site>,v:Seq<OriginId>)->bool {
        &&& v.len()==self.store.source@.len()
        &&& forall |s:Site| #[trigger] m.contains(s) ==> {
            let c=self.row(f,s);
            self.image(f,m,f.edges@[s].target.0).contains(v.subrange(c.lower(),c.limit as int))
        }
        &&& forall |k:int| 0<=k<v.len() && !#[trigger] self.exposed(f,m,k) ==> v[k]==self.store.source@[k]
    }
    proof fn install(self,f:Frames,m:ISet<Site>,s:Site,u:Seq<OriginId>,v:Seq<OriginId>)
        requires self.partition(),self.bound(f),self.selected(f,m,u),f.edges@.contains_key(s),f.edges@[s].inputs@.len()>0,
            forall |k:Site| #[trigger] m.contains(k) ==> f.edges@.contains_key(k),
            v.len()==u.len(), v.subrange(self.row(f,s).lower(),self.row(f,s).limit as int)==f.edges@[s].inputs@,
            forall |i:int| 0<=i<v.len() && !(self.row(f,s).lower()<=i<self.row(f,s).limit) ==> #[trigger] v[i]==u[i]
        ensures self.selected(f,m.insert(s),v)
    {
        reveal(Tables::ranges);
        reveal(Tables::selected);
        let c=self.row(f,s);
        let b=m.insert(s);
        let t=f.edges@[s].target;
        assert(b.contains(s));
        assert forall |k:Site| #[trigger] b.contains(k) implies {
            let p=self.row(f,k);
            self.image(f,b,f.edges@[k].target.0).contains(v.subrange(p.lower(),p.limit as int))
        } by {
            if f.edges@[k].target!=t {
                let p=self.row(f,k);
                let x=u.subrange(p.lower(),p.limit as int);
                let i=f.edges@[k].target.0;
                assert(c.limit<=p.lower() || p.limit<=c.lower());
                assert(v.subrange(p.lower(),p.limit as int)=~=x);
                let w=choose |w:Site| #[trigger] m.contains(w) && f.edges@[w].target.0==i && f.edges@[w].inputs@==x;
                assert(b.contains(w));
            }
        }
        assert forall |k:int| 0<=k<v.len() && !#[trigger] self.exposed(f,b,k) implies v[k]==self.store.source@[k] by {
            if self.exposed(f,m,k) {
                let w=choose |w:Site| #[trigger] m.contains(w) && self.row(f,w).lower()<=k<self.row(f,w).limit;
                assert(b.contains(w));
            }
        }
    }
}
impl ApplicationStep {
    spec fn sends(self,a:Tables,b:Tables,r:Reader,id:InstanceId,v:Invocation,t:&TypeTable,start:Facts,rows:Transfer,y:Facts,edge:Edge)->bool {
        let w=self.entered;
        let f=self.names.objects@;
        let k=id.0 as int;
        let c=b.cells@[k];
        &&& self.key.captures(rows,self.names,v.inputs(v.length()),0,r)
        &&& self.key.rooted(f.len())
        &&& edge.target==id && edge.inputs@==f
        &&& w.uses(v.template,f.len(),self.key,id)
        &&& entered(Tables{args:w.args,..a},w,id,t,*v.body,self.key,f,start,self.q)
        &&& c.formals==f.len()+1 && w.cells@[k].names.objects@.is_prefix_of(c.names.objects@)
        &&& self.reply.captures(rows,c.names,id.ports(),c.formals,r)
        &&& binds(f,b.created@,a.cells@[r.0.0 as int].group,r,c.names.objects@,w.module,b.module,b.store,b.cells@,self.actual) && self.actual.len()==c.names.objects@.len()
        &&& edge.fields@==self.reply.links(c.names.objects@,self.actual,b.store)
        &&& self.exits@==v.exits() && self.reply.sent(r.0,Some(self.exits),self.actual,b.store,self.q,y)
    }
}
impl Kernel {
    spec fn recursive(self,r:Reader,g:Seq<usize>,id:InstanceId)->bool {
        g[candidate(self.frames.items@,r.0)]==g[candidate(self.frames.items@,id)]
    }
    #[verifier::inline]
    spec fn recurrence(self,a:Tables,r:Reader,id:InstanceId,call:Invocation,t:&TypeTable,q:Facts)->bool {
        let group=a.cells@[r.0.0 as int].group;
        let xs=call.inputs(call.length());
        generated(q,self.agenda@,|z:Facts|
            (id.0>=a.cells@.len() ==> instance(*call.body,t,id,group,z))
            && connects(id,xs,call.exits(),xs.len() as int,3,z))
    }
    spec fn binding(self,c:Code,r:Reader,id:InstanceId)->Invocation<'static> {
        let b=c[candidate(self.frames.items@,r.0)];
        let k=self.frames.items@[id.0 as int];
        Invocation{caller:r.0,site:&b.calls@[r.1 as int],template:k,body:&c[k.0 as int]}
    }
    #[verifier::opaque]
    spec fn exchange(rows:Transfer,y:Facts,a:Tables,b:Tables,r:Reader,id:InstanceId,v:Invocation,t:&TypeTable,q:Facts,edge:Edge)->bool {
        exists |e:ApplicationStep| #[trigger] e.sends(a,b,r,id,v,t,q,rows,y,edge)
    }
    spec fn delivered(self,h:Self,a:Tables,b:Tables,c:Code,g:Seq<usize>,r:Reader,t:&TypeTable)->bool {
        &&& forall |s:Site| s!=(r.0.0,r.1) ==> #[trigger] self.frames.edges@.get(s)==h.frames.edges@.get(s)
        &&& match self.frames.edges@.get((r.0.0,r.1)) {
            None=>self.agenda@==h.agenda@,
            Some(e)=>{
                let id=e.target;
                let v=self.binding(c,r,id);
                let q=v.promise(h.agenda@);
                if self.recursive(r,g,id) {
                    e.inputs@.len()==0 && e.fields@.len()==0 && self.recurrence(a,r,id,v,t,q) && b.members@.get((a.cells@[r.0.0 as int].group,v.template.0))==Some(id)
                } else {
                    Self::exchange(self.rows,self.agenda@,a,b,r,id,v,t,q,e)
                }
            }
        }
    }
}
spec fn candidate(s:Templates,i:InstanceId)->int {s[i.0 as int].0 as int}
}
