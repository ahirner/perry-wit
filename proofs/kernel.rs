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
            let r=Reader(InstanceId(i),j);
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

    pub(super) closed spec fn independent(self,code:&[Summary],types:&TypeTable,out:Option<Bodies>) -> bool {
        let d=Dispatch { frames:&self.frames,code,types };
        d.ready() && self.observations(d,out is Some).exact() && (out matches Some(v) ==> d.planned(v) && d.compact(v))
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
spec fn jobs(i:InstanceId,n:nat)->ISet<Reader> { ISet::new(|r:Reader|r.0==i && r.1<n) }
impl Kernel {
    spec fn seeded(self,h:Self,a:Tables,b:Tables,cell:Application,c:Code,t:&TypeTable)->bool {
        let i=a.cells@.len() as int;
        let id=InstanceId(i as u32);
        let k=self.frames.items@[i];
        let s=c[k.0 as int];
        &&& b.cells@==a.cells@.push(cell) && b.store==a.store && b.args==a.args && b.memo==a.memo && b.created==a.created
        &&& hash_map_inv(&b.members) && b.members@==a.members@.insert((cell.group,k.0),id)
        &&& self.rows.pending()==h.rows.pending().union(jobs(id,s.calls@.len()))
        &&& generated(h.agenda@,self.agenda@,|z:Facts|instance(s,t,id,cell.group,z))
    }
}
#[verifier::opaque]
spec fn instance(s:Summary,t:&TypeTable,id:InstanceId,group:usize,z:Facts)->bool {
    s.instantiated(id,s.effects@.len(),z) && s.linked(id,world(group),s.links@.len(),z)
            && ((s.contract matches Some(w) && t.form(w.result) matches TyKind::Fixed(Aggregate::Array(_))) ==>
                z.contains(Fact::Consume((id.env())(Place::Result),Use::Select(Key::Fixed(Property::Element),Part::Data,Port::Read(id.at((u32::MAX-5) as u32))))))
}
spec fn entered(a:Tables,b:Tables,id:InstanceId,t:&TypeTable,s:Summary,key:Interface,x:Seq<OriginId>,ext:bool,q:Facts,z:Facts)->bool {
    if id.0<a.cells@.len() {q==z && a==b}
    else {
        let vs=b.cells@[id.0 as int].names.objects@;
        &&& id.0==a.cells@.len() && vs.len()==x.len() && renamed(a.store,b.store,x,vs,ext,id)
        &&& exists |y:Facts| #[trigger] key.sent(id,None,vs,b.store,q,y) &&
            generated(y,z,|w:Facts|instance(s,t,id,id.0 as usize,w))
    }
}

type Templates=Seq<TemplateId>;
type Roots=Seq<(u32,Slot)>;
type Cache=(u32,usize,usize);
type Memos=Map<Cache,Vec<(Interface,InstanceId)>>;
spec fn task(r:Reader,c:Code,ids:Templates)->bool {
    let i=r.0.0 as int;
    i<ids.len() && r.1<c[ids[i].0 as int].calls@.len()
}
spec fn usable(c:Code,t:&TypeTable)->bool {
    defined(c) && forall |i:int,j:int| 0<=i<c.len() && 0<=j<c[i].calls@.len() ==>
        ((#[trigger] c[i].calls@[j]).callee matches Some(id) ==> id.0<c.len())
}
impl Application {
    spec fn legal(self,c:Code,ids:Templates)->bool {
        &&& self.group<ids.len()
        &&& self.formals<=self.names.objects@.len() && self.names.valid()
    }
}
impl Tables {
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
        &&& n<=ids.len() && self.store.valid()
        &&& hash_map_inv(&self.created) && hash_map_inv(&self.memo) && hash_map_inv(&self.members)
        &&& forall |i:int| 0<=i<n ==> (#[trigger] self.cells@[i]).legal(c,ids)
        &&& forall |k:(usize,u32)| self.members@.contains_key(k) ==> {
            let i=(#[trigger] self.members@[k]).0 as int;
            i<n && ids[i].0==k.1 && self.cells@[i].group==k.0
        }
        &&& forall |k:Cache,j:int| self.memo@.contains_key(k) && 0<=j<self.memo@[k]@.len() ==> {
            let (q,x)=#[trigger] self.memo@[k]@[j];
            let i=x.0 as int;
            i<n && ids[i].0==k.0 && self.cells@[i].formals==k.1 && q.0@.len()==k.2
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
        let call=c[self.frames.items@[r.0.0 as int].0 as int].calls@[r.1 as int];
        self.issued(r)==self.rows.target(t,r.0,call) &&
        (call.callee is None ==> self.rows.listens(crate::index::Node::Slot(r.0.at(call.inputs.arguments@[0])),r))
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
            if x.callee is None {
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
            if s!=r {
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
        &&& forall |s:Site| s!=(r.0.0,r.1) ==> #[trigger] z.frames.targets@.get(s)==self.frames.targets@.get(s)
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
spec fn renamed(a:Store,b:Store,x:Seq<OriginId>,y:Seq<OriginId>,ext:bool,id:InstanceId)->bool {
    forall |i:int| 0<=i<y.len() ==> {
        let o=#[trigger] y[i];
        if ext && i==0 {o==world(id.0 as usize)}
        else { !a.knows(o) && b.knows(o) && b.knows(x[i]) && b.home(o)==b.home(x[i]) }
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
type Fresh=Map<(u32,usize,usize),OriginId>;
spec fn binds(x:Seq<OriginId>,m:Fresh,r:Reader,y:Seq<OriginId>)->bool {
    &&& x.is_prefix_of(y)
    &&& forall |j:int| x.len()<=j<y.len() ==> m.get((r.0.0,r.1,(j-x.len()) as usize))==Some(#[trigger] y[j])
}
struct ApplicationStep {
    key:Interface, names:Names, entered:Tables, q:Facts,
    reply:Interface, exits:[Slot;3], actual:Seq<OriginId>,
}
impl ApplicationStep {
    spec fn sends(self,a:Tables,b:Tables,r:Reader,id:InstanceId,v:Invocation,t:&TypeTable,ext:bool,start:Facts,rows:Transfer,y:Facts)->bool {
        let w=self.entered;
        let f=self.names.objects@;
        let k=id.0 as int;
        let c=b.cells@[k];
        &&& self.key.captures(rows,self.names,v.inputs(v.length()),0,r)
        &&& self.key.rooted(f.len())
        &&& w.uses(v.template,f.len(),self.key,id)
        &&& entered(Tables{args:w.args,..a},w,id,t,*v.body,self.key,f,ext,start,self.q)
        &&& c.formals==f.len() && w.cells@[k].names.objects@.is_prefix_of(c.names.objects@)
        &&& self.reply.captures(rows,c.names,id.ports(),c.formals,r)
        &&& binds(f,b.created@,r,self.actual) && self.actual.len()==c.names.objects@.len()
        &&& self.exits@==v.exits() && self.reply.sent(r.0,Some(self.exits),self.actual,b.store,self.q,y)
    }
}
impl Kernel {
    spec fn recursive(self,r:Reader,g:Seq<(usize,bool)>,id:InstanceId)->bool {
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
    spec fn exchange(rows:Transfer,y:Facts,a:Tables,b:Tables,r:Reader,id:InstanceId,v:Invocation,t:&TypeTable,ext:bool,q:Facts)->bool {
        exists |e:ApplicationStep| #[trigger] e.sends(a,b,r,id,v,t,ext,q,rows,y)
    }
    spec fn delivered(self,h:Self,a:Tables,b:Tables,c:Code,g:Seq<(usize,bool)>,r:Reader,t:&TypeTable)->bool {
        match self.frames.targets@.get((r.0.0,r.1)) {
            None=>self.agenda@==h.agenda@,
            Some(id)=>{
                let v=self.binding(c,r,id);
                let q=v.promise(h.agenda@);
                if self.recursive(r,g,id) {
                    self.recurrence(a,r,id,v,t,q) && b.members@.get((a.cells@[r.0.0 as int].group,v.template.0))==Some(id)
                } else {
                    Self::exchange(self.rows,self.agenda@,a,b,r,id,v,t,g[v.template.0 as int].1,q)
                }
            }
        }
    }
}
spec fn candidate(s:Templates,i:InstanceId)->int {s[i.0 as int].0 as int}
}
