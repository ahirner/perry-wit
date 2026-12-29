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
        let a=b.calls@[j as int].inputs;
        match self.rows.target(d.types,InstanceId(i),b.calls@[j as int]) {
            None=>None,
            Some(k)=>Some((k,Seq::new(d.code@[k.0 as int].parameters@.len(),|r:int|
                if r<a.arguments@.len() { self.formal(i,a.arguments@[r]) }
                else if a.spread.is_some() { None } else { Some(crate::Ty::VOID) })))
        }
    }

    spec fn issued_body(self,d:Dispatch,s:Site) -> Option<EntryView> {
        let (i,j)=s;
        if !d.assigned(i,j) {None} else {
            let call=d.at(i as int,j as int);
            Some((call.template,Seq::new(call.body.parameters@.len(),|r:int|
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
                self.frames.targets@.contains_key((i,j)) ==> #[trigger] d.assigned(i,j)
        ensures self.rows.certified(&d),self.observations(d,d.resolved()).exact()
    {
        assert forall |s:Site| #![trigger self.frames.targets@.contains_key(s)] #![trigger self.issued_body(d,s)] self.frames.valid_site(d.code@,s.0 as int,s.1 as int)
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
        let e=crate::transfer::Emission { frames:&self.issued,code,types };
        d.ready() && self.observations(d,out is Some).exact() && (out matches Some(v) ==> {
            &&& e.ready() && e.planned(v) && e.compact(v)
            &&& exists |r:Transfer| r.history()==self.rows.history() && #[trigger] r.handoff::<I>(&d,&e,v,roots)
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
        &&& b.module==a.module && b.cells@==a.cells@.push(cell) && b.store==a.store && b.args==a.args && b.memo==a.memo && b.created==a.created && b.inputs==a.inputs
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
        ((#[trigger] c[i].calls@[j]).callee matches Some(id) ==> id.0<c.len())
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
    spec fn partition(self)->bool {Self::ranges(self.cells@,self.store.source@.len(),self.inputs@)}
    #[verifier::opaque]
    spec fn ranges(v:Seq<Application>,n:nat,inputs:Map<Site,(InstanceId,Vec<OriginId>)>)->bool {
        &&& forall |i:int| 0<=i<v.len() ==> {
            let c=#[trigger] v[i];
            &&& 0<=c.lower() && c.limit<=n
            &&& forall |k:int| 0<=k<c.width() ==> (#[trigger] c.names.objects@[k]).0.0==u32::MAX && c.names.objects@[k].0.1==c.lower()+k
        }
        &&& forall |i:int,j:int| 0<=i<j<v.len() ==> (#[trigger] v[i]).limit<=(#[trigger] v[j]).lower()
        &&& forall |s:Site| inputs.contains_key(s) ==> {
            let (id,xs)=#[trigger] inputs[s];
            id.0<v.len() && xs@.len()==v[id.0 as int].width()
        }
    }
    proof fn revision(self,z:Self,i:int,s:Site)
        requires self.partition(),0<=i<self.cells@.len()==z.cells@.len(),self.store.source@.len()<=z.store.source@.len(),
            self.cells@[i].formals<=self.cells@[i].names.objects@.len(),
            self.cells@[i].names.objects@.is_prefix_of(z.cells@[i].names.objects@),
            z.cells@==self.cells@.update(i,Application{names:z.cells@[i].names,..self.cells@[i]}),
            forall |k:Site| k!=s ==> #[trigger] z.inputs@.get(k)==self.inputs@.get(k),
            z.inputs@.contains_key(s) ==> z.inputs@[s].0.0==i && z.inputs@[s].1@.len()==self.cells@[i].width()
        ensures z.partition()
    {
        reveal(Tables::ranges);
        let x=self.cells@[i];
        let y=z.cells@[i];
        assert forall |k:int| 0<=k<y.width() implies
            (#[trigger] y.names.objects@[k]).0.0==u32::MAX && y.names.objects@[k].0.1==y.lower()+k by {
            assert(x.names.objects@[k]==y.names.objects@[k]);
        }
        assert forall |k:Site| z.inputs@.contains_key(k) implies {
            let (id,xs)=#[trigger] z.inputs@[k];
            id.0<z.cells@.len() && xs@.len()==z.cells@[id.0 as int].width()
        } by {if k!=s {assert(z.inputs@.get(k)==self.inputs@.get(k));}}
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
        &&& self.separate() && hash_map_inv(&self.inputs) && hash_map_inv(&self.memo) && hash_map_inv(&self.members)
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
        match self.frames.targets@.get((r.0.0,r.1)) {
            None=>None,
            Some(i)=>Some(self.frames.items@[i.0 as int]),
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
        (call.callee is None ==> self.rows.listens(crate::index::Node::Slot(r.0.at(call.inputs.arguments@[0])),r))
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
            if r.2==Topic::Call && x.callee is None {
                let i=r.0.at(x.inputs.arguments@[0]);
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
                assert(self.frames.targets@.get(k)==z.frames.targets@.get(k));
                if self.frames.targets@.contains_key(k) {
                    let j=self.frames.targets@[k].0 as int;
                    assert(j<self.frames.items@.len() && self.frames.items@[j]==z.frames.items@[j]);
                }
                let x=c[self.frames.items@[i].0 as int].calls@[s.1 as int];
                if x.callee is None {
                    let n=crate::index::Node::Slot(s.0.at(x.inputs.arguments@[0]));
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
            #[trigger] z.frames.targets@.get(s)==self.frames.targets@.get(s) && z.frames.fields(s)==self.frames.fields(s)
        &&& self.rows.watchers()<=z.rows.watchers()
    }
    spec fn run(self,c:Code,t:&TypeTable,b:Tables)->bool {
        let ids=self.frames.items@;
        &&& self.frames.wired(c) && hash_map_inv(&self.frames.homes)
        &&& self.rows.start(t) && b.valid(c,ids)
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
    spec fn sites(self,f:Frames,code:Code,a:Seq<bool>,i:int,j:int)->ISet<Site> {
        ISet::new(|s:Site| {
            let u=s.0 as int;
            (u<i || (u==i && s.1<j)) && u<a.len() && a[u] && s.1<code[f.items@[u].0 as int].calls@.len()
                && self.inputs@.contains_key(s) && f.targets@.get(s)==Some(self.inputs@[s].0)
        })
    }
    spec fn row(self,s:Site)->Application { self.cells@[self.inputs@[s].0.0 as int] }
    spec fn represents(self,v:Seq<OriginId>,m:ISet<Site>,s:Site)->bool {
        let c=self.row(s);
        let id=self.inputs@[s].0;
        m.contains(s) && v.subrange(c.lower(),c.limit as int)==self.incoming(s,id)
    }
    #[verifier::opaque]
    spec fn selected(self,m:ISet<Site>,v:Seq<OriginId>)->bool {
        &&& v.len()==self.store.source@.len()
        &&& forall |s:Site| #[trigger] m.contains(s) ==> exists |w:Site|
            #[trigger] self.represents(v,m,w) && self.inputs@[s].0==self.inputs@[w].0
        &&& forall |k:int| 0<=k<v.len() && (#[trigger] v[k])!=self.store.source@[k] ==>
            exists |s:Site| #[trigger] m.contains(s) && self.row(s).lower()<=k<self.row(s).limit
    }
    proof fn install(self,m:ISet<Site>,s:Site,u:Seq<OriginId>,v:Seq<OriginId>)
        requires self.partition(),self.selected(m,u),self.inputs@.contains_key(s),
            forall |k:Site| #[trigger] m.contains(k) ==> self.inputs@.contains_key(k),
            v.len()==u.len(), v.subrange(self.row(s).lower(),self.row(s).limit as int)==self.inputs@[s].1@,
            forall |i:int| 0<=i<v.len() && !(self.row(s).lower()<=i<self.row(s).limit) ==> #[trigger] v[i]==u[i]
        ensures self.selected(m.insert(s),v)
    {
        reveal(Tables::ranges);
        reveal(Tables::selected);
        let b=m.insert(s);
        let t=self.inputs@[s].0;
        assert(self.represents(v,b,s));
        assert forall |k:Site| #[trigger] b.contains(k) implies exists |w:Site|
            #[trigger] self.represents(v,b,w) && self.inputs@[k].0==self.inputs@[w].0 by {
            if self.inputs@[k].0!=t {
                let w=choose |w:Site| #[trigger] self.represents(u,m,w) && self.inputs@[k].0==self.inputs@[w].0;
                let c=self.row(w);
                assert(v.subrange(c.lower(),c.limit as int)=~=u.subrange(c.lower(),c.limit as int));
                assert(self.represents(v,b,w));
            }
        }
        assert forall |i:int| 0<=i<v.len() && (#[trigger] v[i])!=self.store.source@[i] implies
            exists |k:Site| #[trigger] b.contains(k) && self.row(k).lower()<=i<self.row(k).limit by {
            if v[i]==u[i] {
                let w=choose |k:Site| #[trigger] m.contains(k) && self.row(k).lower()<=i<self.row(k).limit;
                assert(b.contains(w));
            }
        }
    }
    spec fn incoming(self,site:Site,id:InstanceId)->Seq<OriginId> {
        match self.inputs@.get(site) {Some((t,v)) if t==id=>v@,_=>seq![]}
    }
}
impl ApplicationStep {
    spec fn sends(self,a:Tables,b:Tables,r:Reader,id:InstanceId,v:Invocation,t:&TypeTable,start:Facts,rows:Transfer,y:Facts,fields:Seq<(OriginId,Slot)>)->bool {
        let w=self.entered;
        let f=self.names.objects@;
        let k=id.0 as int;
        let c=b.cells@[k];
        &&& self.key.captures(rows,self.names,v.inputs(v.length()),0,r)
        &&& self.key.rooted(f.len())
        &&& b.incoming((r.0.0,r.1),id)==f
        &&& w.uses(v.template,f.len(),self.key,id)
        &&& entered(Tables{args:w.args,..a},w,id,t,*v.body,self.key,f,start,self.q)
        &&& c.formals==f.len()+1 && w.cells@[k].names.objects@.is_prefix_of(c.names.objects@)
        &&& self.reply.captures(rows,c.names,id.ports(),c.formals,r)
        &&& binds(f,b.created@,a.cells@[r.0.0 as int].group,r,c.names.objects@,w.module,b.module,b.store,b.cells@,self.actual) && self.actual.len()==c.names.objects@.len()
        &&& fields==self.reply.links(c.names.objects@,self.actual,b.store)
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
        Invocation{caller:r.0,site:&b.calls@[r.1 as int].inputs,adapter:b.adapter,template:k,body:&c[k.0 as int]}
    }
    #[verifier::opaque]
    spec fn exchange(rows:Transfer,y:Facts,a:Tables,b:Tables,r:Reader,id:InstanceId,v:Invocation,t:&TypeTable,q:Facts,fields:Seq<(OriginId,Slot)>)->bool {
        exists |e:ApplicationStep| #[trigger] e.sends(a,b,r,id,v,t,q,rows,y,fields)
    }
    spec fn delivered(self,h:Self,a:Tables,b:Tables,c:Code,g:Seq<usize>,r:Reader,t:&TypeTable)->bool {
        &&& forall |s:Site,i:InstanceId| s!=(r.0.0,r.1) && h.frames.targets@.get(s)==Some(i)
            && i.0<a.cells@.len() && a.cells@[i.0 as int].formals>0 ==> #[trigger] b.incoming(s,i)==a.incoming(s,i)
        &&& match self.frames.targets@.get((r.0.0,r.1)) {
            None=>self.agenda@==h.agenda@,
            Some(id)=>{
                let v=self.binding(c,r,id);
                let q=v.promise(h.agenda@);
                if self.recursive(r,g,id) {
                    self.recurrence(a,r,id,v,t,q) && b.members@.get((a.cells@[r.0.0 as int].group,v.template.0))==Some(id)
                } else {
                    Self::exchange(self.rows,self.agenda@,a,b,r,id,v,t,q,self.frames.fields((r.0.0,r.1)))
                }
            }
        }
    }
}
spec fn candidate(s:Templates,i:InstanceId)->int {s[i.0 as int].0 as int}
}
