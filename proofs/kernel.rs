verus! {
use vstd::std_specs::hash::hash_map_inv;
type Code=Seq<Summary>;
impl Kernel {
    pub(super) closed spec fn ready(self,c:Code,t:&TypeTable)->bool {
        self.frames.roots() && self.frames.wired(c) && hash_map_inv(&self.frames.homes) &&
        self.rows.start(t) && self.rows.ready@==ISet::empty() && self.rows.watchers()==ISet::empty() && usable(c)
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

    /// On the least root-closed graph every existing edge has a visible
    /// target. A missing assignment therefore witnesses a missing demand.
    proof fn admission(self,d:Dispatch,roots:usize,k:Self,gids:Seq<usize>)
        requires d.frames==&self.frames,d.ready(),self.frames.wired(d.code@),self.installed(k),k.answers(d.code@,gids,d.types),k.rows.ready@==ISet::empty(),usable(d.code@),
            self.rows.ready@==ISet::empty(),self.frames.graph(d.code@).reachable(roots,self.frames.active@)
        ensures self.rows.certified(&d),self.observations(d,d.resolved()).exact(),
            d.resolved()==self.frames.graph(d.code@).complete(self.frames.active@)
    {
        let g=self.frames.graph(d.code@);
        let b=self.observations(d,d.resolved());
        assert forall |s:Site| #![trigger b.sites.contains(s)] #![trigger self.frames.edges@.contains_key(s)]
            b.sites.contains(s) implies {
                &&& self.issued_body(d,s)==self.request(d,s)
                &&& (self.request(d,s).is_some()==d.assigned(s.0,s.1))
                &&& self.frames.edges@.contains_key(s) ==> self.rows.linked(&d,s.0,s.1)
            } by {
            let (i,j)=s;
            let r=Reader::call(InstanceId(i),j);
            assert(task(r,d.code@,k.frames.items@));
            let p=choose |p:Self| #[trigger] p.retained(k,r) && p.reply(r,d.code@,gids,d.types);
            reveal(Kernel::reply);
            assert(p.decided(d.code@,d.types,r));
            let call=d.summary(i as int).calls@[j as int];
            if call.callee !is Direct {
                assert(p.rows.listens(crate::index::Node::Slot(r.0.at(call.arguments@[0])),r));
            }
            assert(self.issued(r)==self.rows.target(d.types,r.0,call));
            if self.frames.edges@.contains_key(s) {
                assert(g.site(s) && g.edges.contains_key(s));
                assert(d.assigned(i,j));
                assert(self.issued_body(d,s).unwrap().1 =~= self.request(d,s).unwrap().1);
            }
        }
        if !d.resolved() {
            let (i,j)=choose |i:u32,j:usize| self.frames.valid_site(d.code@,i as int,j as int) && !d.assigned(i,j);
            assert(b.sites.contains((i,j)));
            assert(g.site((i,j)) && !g.edges.contains_key((i,j)));
        }
        assert(b.exact());
    }

    pub(super) closed spec fn independent<I:Interner>(self,base:Self,code:&[Summary],types:&TypeTable,g:Seq<usize>,out:Option<Bodies>) -> bool {
        let d=Dispatch { frames:&self.frames,code,types };
        let roots=base.frames.items@.len() as usize;
        &&& exists |p:Self,b:Tables| #[trigger] p.sealed(base,b,code@,g,types) && self.installed(p)
            && (out matches Some(image) ==> b.selected(p.frames,Tables::bound_sites(p.frames,
                ISet::new(|s:Site|p.frames.graph(code@).site(s) && self.frames.active@[s.0 as int])),image.origins@))
        &&& d.ready() && self.observations(d,out is Some).exact() && (out matches Some(v) ==> {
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

use crate::{fact::{Facts,solution,closed},law::generated};
spec fn defined(c:Code)->bool {forall |k:int| 0<=k<c.len() ==> (#[trigger] c[k]).defined()}
spec fn tasks(i:InstanceId,b:Summary,calls:nat,links:nat)->ISet<Reader> {
    ISet::new(|r:Reader| r.0==i && match r.2 {
        Topic::Call=>r.1<calls,
        Topic::Binding=>i.0>0 && r.1<links && b.links@[r.1 as int].read && b.links@[r.1 as int].address is Module
    })
}
impl Kernel {
    spec fn seeded(self,h:Self,a:Tables,b:Tables,cell:Application,c:Code,t:&TypeTable)->bool {
        let i=a.cells@.len() as int;
        let id=InstanceId(i as u32);
        let k=self.frames.items@[i];
        let s=c[k.0 as int];
        &&& b==Tables{cells:b.cells,members:b.members,..a} && b.cells@==a.cells@.push(cell)
        &&& hash_map_inv(&b.members) && b.members@==a.members@.insert((cell.group,k.0),id)
        &&& self.rows.pending()==h.rows.pending().union(tasks(id,s,s.calls@.len(),s.links@.len()))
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
spec fn task(r:Reader,c:Code,ids:Templates)->bool {
    let b=c[candidate(ids,r.0)];
    r.0.0<ids.len() && tasks(r.0,b,b.calls@.len(),b.links@.len()).contains(r)
}
spec fn usable(c:Code)->bool {
    defined(c) && forall |i:int,j:int| 0<=i<c.len() && 0<=j<c[i].calls@.len() ==>
        (match (#[trigger] c[i].calls@[j]).callee {
            crate::body::Callee::Direct(id) => id.0<c.len(),
            crate::body::Callee::Member{builtins,property} => property.0<c.len() && (forall |r:int| 0<=r<builtins@.len() ==> (#[trigger] builtins@[r]).1.0<c.len()),
            crate::body::Callee::Callback => true,
        })
}
impl Application {
    spec fn width(self)->nat {if self.formals==0 {0} else {(self.formals-1) as nat}}
    spec fn lower(self)->int {self.limit-self.width()}
    spec fn legal(self,ids:Templates)->bool {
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
            self.data.observed(h,t,self.from,seq![(link.local,Slot::module_input(id))],0,r)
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
    spec fn uses(self,t:TemplateId,n:nat,q:Interface,i:InstanceId)->bool {
        let k=(t.0,n as usize,q.0@.len() as usize);
        self.memo@.contains_key(k) && exists |j:int| 0<=j<self.memo@[k]@.len() && {
            let p=#[trigger] self.memo@[k]@[j];p.0.0@==q.0@ && p.1==i
        }
    }
    spec fn has(self,t:TemplateId,n:nat,q:Interface)->bool {
        exists |i:InstanceId| #[trigger] self.uses(t,n,q,i)
    }
    spec fn valid(self,ids:Templates)->bool {
        let n=self.cells@.len();
        &&& self.partition() && n<=ids.len() && self.store.valid() && self.module.valid(self.store.source@.len())
        &&& self.separate() && hash_map_inv(&self.memo) && hash_map_inv(&self.members)
        &&& forall |i:int| 0<=i<n ==> (#[trigger] self.cells@[i]).legal(ids)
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
    spec fn roots(self,c:Code,t:&TypeTable,n:int,q:Facts)->bool {
        &&& q.contains(Fact::Publish(UNDEFINED,Datum::Value(Value::scalar(Ty::VOID))))
        &&& forall |i:int| 0<=i<n ==> #[trigger] instance(c[self.frames.items@[i].0 as int],t,InstanceId(i as u32),0,q)
    }
    spec fn issued(self,r:Reader)->Option<TemplateId> {
        match self.frames.edges@.get((r.0.0,r.1)) {
            None=>None,
            Some(e)=>Some(self.frames.items@[e.target.0 as int]),
        }
    }
    spec fn decided(self,c:Code,t:&TypeTable,r:Reader)->bool {
        let call=c[candidate(self.frames.items@,r.0)].calls@[r.1 as int];
        &&& self.issued(r)==self.rows.target(t,r.0,call)
        &&& call.callee !is Direct ==> self.rows.listens(crate::index::Node::Slot(r.0.at(call.arguments@[0])),r)
    }
    /// Storage projection extends the history without changing any local operand.
    spec fn installed(self,p:Self)->bool {
        &&& self.frames.items==p.frames.items && self.frames.edges==p.frames.edges
        &&& p.rows.history().is_prefix_of(self.rows.history())
        &&& forall |i:Slot| i.0.1<crate::engine::relation::LOCAL_LIMIT ==> #[trigger] crate::index::published(self.rows.history(),i)==crate::index::published(p.rows.history(),i)
    }
    spec fn sealed(self,base:Self,b:Tables,c:Code,g:Seq<usize>,t:&TypeTable)->bool {
        &&& self.active(c,t,b) && self.rows.ready@==ISet::empty() && self.answers(c,g,t)
        &&& base.frames.items@.is_prefix_of(self.frames.items@) && base.rows.facts().union(base.agenda@)<=self.rows.facts()
        &&& base.roots(c,t,base.frames.items@.len() as int,self.rows.facts())
    }
    /// A reader's reply stays current while its observed inputs and
    /// assignment are unchanged and its whole batch remains in the solution.
    spec fn action(self,h:Self,a:Tables,b:Tables,r:Reader,c:Code,g:Seq<usize>,t:&TypeTable)->bool {
        &&& task(r,c,h.frames.items@) && h.progress(self,r,c)
        &&& match r.2 {
            Topic::Call=>self.decided(c,t,r) && self.delivered(h,a,b,c,g,r,t),
            Topic::Binding=>{
                let link=c[candidate(self.frames.items@,r.0)].links@[r.1 as int];
                &&& b.cells==a.cells && self.frames==h.frames && a.module.extends(b.module)
                &&& exists |e:Read| #[trigger] e.transfers(a,b,r,link,h.rows,self.rows,h.agenda@,self.agenda@)
            }
        }
    }
    #[verifier::opaque]
    spec fn reply(self,r:Reader,c:Code,g:Seq<usize>,t:&TypeTable)->bool {
        exists |h:Self,a:Tables,b:Tables| #[trigger] self.action(h,a,b,r,c,g,t)
            && h.active(c,t,a) && h.agenda.size()==0 && self.active(c,t,b)
    }
    spec fn retained(self,z:Self,r:Reader)->bool {
        let k=(r.0.0,r.1);
        &&& self.frames.items@.is_prefix_of(z.frames.items@) && self.agenda@<=z.rows.facts()
        &&& r.2==Topic::Call ==> self.frames.edges@.get(k)==z.frames.edges@.get(k)
        &&& forall |n:crate::index::Node| #[trigger] self.rows.listens(n,r) ==>
            z.rows.listens(n,r) && crate::index::history(self.rows.history(),n)==crate::index::history(z.rows.history(),n)
    }
    spec fn answers(self,c:Code,g:Seq<usize>,t:&TypeTable)->bool {
        forall |r:Reader| #[trigger] task(r,c,self.frames.items@) && !self.rows.ready@.contains(r) ==>
            exists |p:Self| #[trigger] p.retained(self,r) && p.reply(r,c,g,t)
    }
    /// A step consumes one reader. A change to an observed input either leaves
    /// the answer valid or restores the reader before the next observation.
    proof fn advance(self,h:Self,y:Self,z:Self,r:Reader,c:Code,g:Seq<usize>,t:&TypeTable,q:Facts)
        requires self.answers(c,g,t),y.reply(r,c,g,t),self.rows.scheduled(h.rows,Some(r)),h.frames==self.frames,
            h.progress(y,r,c),z.frames==y.frames,y.rows.informs(z.rows),
            solution(t,q,self.rows.facts()),solution(t,y.rows.facts().union(y.agenda@),z.rows.facts())
        ensures z.answers(c,g,t),solution(t,q.union(y.agenda@),z.rows.facts())
    {
        assert forall |u:Facts| #[trigger] closed(t,u) && q.union(y.agenda@)<=u implies z.rows.facts()<=u by {
            assert(q<=u); assert(y.rows.facts().union(y.agenda@)<=u);
        }
        assert forall |s:Reader| #[trigger] task(s,c,z.frames.items@) && !z.rows.ready@.contains(s)
            implies exists |p:Self| #[trigger] p.retained(z,s) && p.reply(s,c,g,t) by {
            if s!=r {assert(task(s,c,self.frames.items@));}
            let p=if s==r {y} else {choose |p:Self| #[trigger] p.retained(self,s) && p.reply(s,c,g,t)};
            assert forall |n:crate::index::Node| #[trigger] p.rows.listens(n,s) implies
                z.rows.listens(n,s) && crate::index::history(p.rows.history(),n)==crate::index::history(z.rows.history(),n) by {
                if s!=r {assert(h.rows.watchers().contains((n,s)));}
                assert(y.rows.watchers().contains((n,s)));
                assert(y.rows.listens(n,s));
            }
            assert(p.retained(z,s));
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
    spec fn active(self,c:Code,t:&TypeTable,b:Tables)->bool {
        self.run(c,t,b) && b.cells@.len()==self.frames.items@.len()
    }
    spec fn run(self,c:Code,t:&TypeTable,b:Tables)->bool {
        let ids=self.frames.items@;
        &&& self.frames.wired(c) && hash_map_inv(&self.frames.homes)
        &&& self.rows.start(t) && b.valid(ids) && b.bound(self.frames)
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
    spec fn untouched(self,f:Frames,m:ISet<Site>,k:int)->bool {
        m.all(|s:Site| !(self.row(f,s).lower()<=k<self.row(f,s).limit))
    }
    spec fn image(self,f:Frames,m:ISet<Site>,s:Site,v:Seq<OriginId>)->bool {
        let c=self.row(f,s);
        m.map(|p:Site|(f.edges@[p].target,f.edges@[p].inputs@))
            .contains((f.edges@[s].target,v.subrange(c.lower(),c.limit as int)))
    }
    #[verifier::opaque]
    spec fn selected(self,f:Frames,m:ISet<Site>,v:Seq<OriginId>)->bool {
        &&& v.len()==self.store.source@.len()
        &&& forall |s:Site| #[trigger] m.contains(s) ==> self.image(f,m,s,v)
        &&& forall |k:int| 0<=k<v.len() && #[trigger] self.untouched(f,m,k) ==> v[k]==self.store.source@[k]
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
        broadcast use ISet::<_>::lemma_iset_map_insert_commute,ISet::<_>::lemma_iset_all_subset;
        let c=self.row(f,s);
        let b=m.insert(s);
        assert(m<=b);
        assert(b.contains(s));
        assert forall |i:int| 0<=i<v.len() && #[trigger] self.untouched(f,b,i) implies v[i]==self.store.source@[i] by {
            assert(self.untouched(f,m,i));
        }
        assert forall |k:Site| #[trigger] b.contains(k) implies self.image(f,b,k,v) by {
            if f.edges@[k].target!=f.edges@[s].target {
                let p=self.row(f,k);
                assert(c.limit<=p.lower() || p.limit<=c.lower());
                assert(v.subrange(p.lower(),p.limit as int)=~=u.subrange(p.lower(),p.limit as int));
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
