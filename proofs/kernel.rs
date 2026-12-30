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
    spec fn entry(self,v:Invocation)->EntryView {
        (v.template,Seq::new(v.body.arity as nat,|r:int|match v.position(r as usize).1 {
            crate::agenda::Actual::Value(x)=>match self.rows.at(v.caller.at(x)) {
                crate::index::Evidence::One(y)=>Some(y.ty),
                _=>None,
            },
            crate::agenda::Actual::Omitted=>Some(crate::Ty::VOID),
            crate::agenda::Actual::Spread(..)=>None,
        }))
    }
    spec fn request(self,d:Dispatch,s:Site)->Option<EntryView> {
        let caller=InstanceId(s.0);
        let b=d.summary(s.0 as int);
        let site=&b.calls@[s.1 as int];
        match self.rows.target(d.types,caller,*site) {
            None=>None,
            Some(template)=>Some(self.entry(Invocation{caller,site,template,body:&d.code@[template.0 as int]})),
        }
    }
    spec fn issued_body(self,d:Dispatch,s:Site)->Option<EntryView> {
        if d.assigned(s.0,s.1) {Some(self.entry(d.at(s.0 as int,s.1 as int)))} else {None}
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
            let r=Reader(InstanceId(i),j);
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
            }
        }
        if !d.resolved() {
            let (i,j)=choose |i:u32,j:usize| self.frames.valid_site(d.code@,i as int,j as int) && !d.assigned(i,j);
            assert(b.sites.contains((i,j)));
            assert(g.site((i,j)) && !g.edges.contains_key((i,j)));
        }
        assert(b.exact());
    }

}
use crate::{instances::Links,index::{evidence,published},body::{Address,Link}};
type Log=Seq<Fact>;
struct Placement { slots:Map<(u32,u32),Slot>, log:Log }
impl Placement {
    spec fn home(self,o:InstanceId,l:Link,p:Links)->Option<Slot> {
        match l.address {
            Address::Module(id)=>Some(Slot::module_storage(id)),
            _=>match evidence(published(self.log,l.location(o))) {
                crate::index::Evidence::One(Value{origin:crate::Provenance::Object(x),..})=>{
                    let (a,r)=crate::instances::owner(p,x).unwrap().0;
                    Some(Slot((a,(r+crate::relation::LOCAL_LIMIT) as u32)))
                },
                _=>None,
            },
        }
    }
    spec fn transfer(self,p:Links,home:Slot,row:Log)->Log {
        row.fold_left(self.log,|h:Log,f:Fact| match f {
            Fact::Publish(_,x)=>{
                let d=match x.object() {Some(y)=>x.on(crate::instances::owner(p,y).unwrap()),_=>x};
                let a=Fact::Publish(home,d);
                if h.contains(a) {h} else {h.push(a)}
            },
            _=>h,
        })
    }
    spec fn assign(self,o:InstanceId,l:Link,p:Links)->Self {
        match self.home(o,l,p) {
            None=>self,
            Some(dst)=>Self{
                slots:self.slots.insert((o.0,l.local),dst),
                log:if l.address is Module {self.log}else{self.transfer(p,dst,published(self.log,o.at(l.local)))},
            }
        }
    }
    spec fn after(self,c:Code,ids:Templates,live:Seq<bool>,p:Links,n:usize,k:usize)->Self
        decreases n,k
    {
        if k>0 {
            self.after(c,ids,live,p,n,(k-1) as usize).assign(InstanceId(n as u32),c[ids[n as int].0 as int].links@[k-1],p)
        } else if n>0 {
            let count=if live[n-1] {c[ids[n-1].0 as int].links@.len()}else{0nat};
            self.after(c,ids,live,p,(n-1) as usize,count as usize)
        } else {self}
    }
}
impl Kernel {
    spec fn placement(self)->Placement { Placement{slots:self.frames.homes@,log:self.rows.history()} }
    spec fn places(self,start:Self,c:Code,n:usize,k:usize)->bool {
        self.placement()==start.placement().after(c,self.frames.items@,self.frames.active@,self.frames.parents(),n,k)
    }
    pub(super) closed spec fn independent<I:Interner>(self,base:Self,code:&[Summary],types:&TypeTable,g:Seq<usize>,out:Option<Bodies>) -> bool {
        let d=Dispatch { frames:&self.frames,code,types };
        let roots=base.frames.items@.len() as usize;
        &&& exists |p:Self,b:Tables| #[trigger] p.sealed(base,b,code@,g,types) && self.installed(p)
            && self.frames.source@==b.cells@.map_values(|c:Application|c.names.objects) && Tables::selected(p.frames,
                ISet::new(|s:Site|p.frames.graph(code@).site(s) && self.frames.active@[s.0 as int]),self.frames.active)
        && self.places(p,code@,self.frames.items@.len() as usize,0)
        &&& self.frames.routed()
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
spec fn tasks(i:InstanceId,calls:nat)->ISet<Reader> {
    ISet::new(|r:Reader| r.0==i && r.1<calls)
}
impl Kernel {
    spec fn seeded(self,h:Self,a:Tables,b:Tables,cell:Application,c:Code,t:&TypeTable)->bool {
        let i=a.cells@.len() as int;
        let id=InstanceId(i as u32);
        let k=self.frames.items@[i];
        let s=c[k.0 as int];
        &&& b==Tables{cells:b.cells,memo:b.memo,..a} && b.cells@==a.cells@.push(cell)
        &&& hash_map_inv(&b.memo) && b.index()==if i<a.roots {a.index().insert((k.0,false,0usize,seq![]),id.0)} else {a.index()}
        &&& self.rows.pending()==h.rows.pending().union(tasks(id,s.calls@.len()))
        &&& generated(h.agenda@,self.agenda@,|z:Facts|instance(s,t,id,cell.group,z))
    }
}
#[verifier::opaque]
spec fn instance(s:Summary,t:&TypeTable,id:InstanceId,group:usize,z:Facts)->bool {
    s.instantiated(id,group as u32,s.effects@.len(),z) && s.linked(id,OriginId::module(group),s.links@.len(),z)
            && ((s.contract matches Some(w) && t.form(w.result) matches TyKind::Fixed(Aggregate::Array(_))) ==>
                z.contains(Fact::Consume((id.env())(Place::Result),Use::Select(0,Key::Fixed(Property::Element),Part::Data,Port::Read(id.at((u32::MAX-5) as u32))))))
}
#[verifier::opaque]
spec fn entered(a:Tables,b:Tables,id:InstanceId,t:&TypeTable,s:Summary,key:Interface,x:Names,q:Facts,z:Facts)->bool {
    if id.0<a.cells@.len() {q==z && a==b}
    else {
        let vs=b.cells@[id.0 as int].names.objects@;
        &&& id.0==a.cells@.len() && vs.len()==x.objects@.len()+1 && renamed(x.objects@.len(),vs,id)
        &&& exists |y:Facts| #[trigger] key.sent(id,None,x,vs,b.store,q,y) &&
            generated(y,z,|w:Facts|instance(s,t,id,id.0 as usize,w))
    }
}

type Templates=Seq<TemplateId>;
type Roots=Seq<(u32,Slot)>;
type Cache=(u32,bool,usize,Seq<crate::packet::Word>);
type Memo=Map<Cache,u32>;
broadcast use {crate::instances::activity,vstd::std_specs::vec::lemma_vec_obeys_deep_eq,vstd::std_specs::vec::lemma_vec_obeys_view_eq};
spec fn task(r:Reader,c:Code,ids:Templates)->bool {
    let b=c[candidate(ids,r.0)];
    r.0.0<ids.len() && tasks(r.0,b.calls@.len()).contains(r)
}
spec fn usable(c:Code)->bool {
    defined(c) && forall |i:int,j:int| 0<=i<c.len() && 0<=j<c[i].calls@.len() ==>
        (match (#[trigger] c[i].calls@[j]).callee {
            crate::body::Callee::Direct(id) => id.0<c.len(),
            crate::body::Callee::Override{inherited,shadowed,..}=>inherited.0<c.len() && shadowed.0<c.len(),
            crate::body::Callee::Member{builtins,property} => property.0<c.len() && (forall |r:int| 0<=r<builtins@.len() ==> (#[trigger] builtins@[r]).1.0<c.len()),
            crate::body::Callee::Callback(_,routes) => routes matches Some((start,n)) ==> start.0+n <= c.len(),
        })
}
impl Application {
    spec fn width(self)->nat {if self.formals==0 {0} else {(self.formals-1) as nat}}
    spec fn legal(self,ids:Templates)->bool {
        &&& self.group<ids.len()
        &&& self.formals<=self.names.objects@.len() && self.names.valid()
    }
}
impl Tables {
    spec fn index(self)->Memo { self.memo.deep_view() }
    spec fn uses(self,t:TemplateId,n:Names,q:Interface,i:InstanceId)->bool {
        self.index().get((t.0,true,n.objects@.len() as usize,q.stamp(n)))==Some(i.0)
    }
    spec fn member(self,ids:Templates,g:usize,t:TemplateId)->Option<u32> {
        if g>0 && ids[g as int]==t {Some(g as u32)} else {self.index().get((t.0,false,g,seq![]))}
    }
    spec fn keeps(self,b:Self)->bool {
        &&& self.index().submap_of(b.index()) && self.roots==b.roots
        &&& forall |i:int| 0<=i<self.cells@.len() ==> (#[trigger] b.cells@[i]).group==self.cells@[i].group
    }
    #[verifier::opaque]
    spec fn charged(m:Memo,ids:Templates,g:usize,i:int)->bool {
        &&& g>0 ==> m.values().contains(g as u32)
        &&& if g>0 && ids[g as int]==ids[i] {g==i}
            else {m.get((ids[i].0,false,g,seq![]))==Some(i as u32)}
    }
    proof fn extend(self,z:Self,ids:Templates,k:int)
        requires self.valid(ids),0<=k<self.cells@.len(),self.memo==z.memo && self.roots==z.roots,
            z.store.valid(),z.cells@==self.cells@.update(k,z.cells@[k]),
            z.cells@[k].group==self.cells@[k].group,z.cells@[k].formals==self.cells@[k].formals,
            z.cells@[k].names.valid(),self.cells@[k].names.objects@.is_prefix_of(z.cells@[k].names.objects@)
        ensures z.valid(ids),self.keeps(z)
    {}
    spec fn issued(self,ids:Templates,r:nat)->Seq<(u32,Option<Cache>)> {
        Seq::new((ids.len()-r) as nat,|j:int| {
            let g=self.cells@[r+j].group;
            (ids[r+j].0,if g==0 {None}else{self.index().invert().get(g as u32)})
        })
    }
    /// Inverting the memo charges recursive bodies to their group's entry.
    proof fn budget(self,ids:Templates)
        requires self.valid(ids),self.roots<=self.cells@.len()==ids.len()<=u32::MAX
        ensures crate::requests::linear(self.issued(ids,self.roots as nat))
    {
        reveal(Tables::charged);
        self.index().lemma_invert_is_injective();
        let r=self.roots;
        let xs=self.issued(ids,r as nat);
        assert forall |i:int,j:int| 0<=i<xs.len() && 0<=j<xs.len() && i!=j implies #[trigger] xs[i]!=#[trigger] xs[j] by {
            assert(self.cells@[r+i].group<=r+i && self.cells@[r+j].group<=r+j);
        }
        crate::requests::charge_once(xs);
    }
    spec fn has(self,t:TemplateId,n:Names,q:Interface)->bool {
        exists |i:InstanceId| #[trigger] self.uses(t,n,q,i)
    }
    spec fn valid(self,ids:Templates)->bool {
        let n=self.cells@.len();
        &&& n<=ids.len()<=FORMAL && self.store.valid()
        &&& hash_map_inv(&self.memo)
        &&& forall |i:int| 0<=i<n ==> {
            let c=#[trigger] self.cells@[i];
            let g=c.group;
            &&& c.legal(ids) && g<=i
            &&& i<self.roots ==> g==0
            &&& i>=self.roots ==> Self::charged(self.index(),ids,g,i)
            &&& g>0 ==> self.cells@[g as int].group==g
        }
        &&& forall |k:Cache| self.index().contains_key(k) ==> {
            let i=#[trigger] self.index()[k] as int;
            &&& i<n && ids[i].0==k.0
            &&& if k.1 {
                self.cells@[i].group==i && self.cells@[i].formals==k.2+1 && exists |q:Interface,n:Names| #[trigger] q.stamp(n)==k.3 && n.objects@.len()==k.2 && q.fits(false,n)
            } else {self.cells@[i].group==k.2 && (k.2==0 || k.2<i) && k.3.len()==0}
        }
    }
}
impl Kernel {
    spec fn roots(self,c:Code,t:&TypeTable,n:int,q:Facts)->bool {
        &&& q.contains(Fact::Publish(UNDEFINED,Value::scalar(Ty::VOID)))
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
        &&& b.roots==base.frames.items@.len()
        &&& crate::requests::linear(b.issued(self.frames.items@,base.frames.items@.len()))
        &&& base.frames.items@.is_prefix_of(self.frames.items@) && base.rows.facts().union(base.agenda@)<=self.rows.facts()
        &&& base.roots(c,t,base.frames.items@.len() as int,self.rows.facts())
    }
    /// A reader's reply stays current while its observed inputs and
    /// assignment are unchanged and its whole batch remains in the solution.
    spec fn action(self,h:Self,a:Tables,b:Tables,r:Reader,c:Code,g:Seq<usize>,t:&TypeTable)->bool {
        &&& task(r,c,h.frames.items@) && h.progress(self,r,c)
        &&& a.keeps(b)
        &&& self.decided(c,t,r) && self.delivered(h,a,b,c,g,r,t)
    }
    #[verifier::opaque]
    spec fn reply(self,r:Reader,c:Code,g:Seq<usize>,t:&TypeTable)->bool {
        exists |h:Self,a:Tables,b:Tables| #[trigger] self.action(h,a,b,r,c,g,t)
            && h.active(c,t,a) && h.agenda.size()==0 && self.active(c,t,b)
    }
    spec fn retained(self,z:Self,r:Reader)->bool {
        let k=(r.0.0,r.1);
        &&& self.frames.items@.is_prefix_of(z.frames.items@) && self.agenda@<=z.rows.facts() && self.frames.edges.extends(z.frames.edges)
        &&& self.frames.edges@.get(k)==z.frames.edges@.get(k)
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
        &&& self.grows(z,c) && self.frames.edges.extends(z.frames.edges)
        &&& forall |s:Site| s!=(r.0.0,r.1) ==>
            #[trigger] z.frames.edges@.get(s)==self.frames.edges@.get(s)
        &&& self.rows.watchers()<=z.rows.watchers()
    }
    spec fn active(self,c:Code,t:&TypeTable,b:Tables)->bool {
        self.run(c,t,b) && b.roots<=b.cells@.len()==self.frames.items@.len()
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
spec fn renamed(n:nat,y:Seq<OriginId>,id:InstanceId)->bool {
    forall |i:int| 0<=i<y.len() ==> #[trigger] y[i]==if i==n {OriginId::module(id.0 as usize)}
        else {OriginId(((FORMAL+id.0) as u32,i as u32))}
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
struct ApplicationStep {
    key:Interface, names:Names, entered:Tables, q:Facts,
    reply:Interface, exits:[Slot;3],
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
    #[verifier::opaque]
    spec fn selected(f:Frames,sites:ISet<Site>,a:Activity)->bool {
        &&& forall |s:Site| #[trigger] sites.contains(s) && f.edges@.contains_key(s) &&
            f.edges@[s].inputs@.len()>0 ==> a.0@[f.edges@[s].target.0 as int] is Via
        &&& forall |i:int| 0<=i<a.0@.len() ==> ((#[trigger] a.0@[i]) matches Ingress::Via(from,j) ==> {
            let key=(from.0,j);
            sites.contains(key) && f.edges@.contains_key(key) && f.edges@[key].target.0==i && f.edges@[key].inputs@.len()>0
        })
    }
    proof fn observe(f:Frames,seen:ISet<Site>,s:Site,a:Activity,b:Activity)
        requires Self::selected(f,seen,a),
            match f.edges@.get(s) {
                None=>a==b,
                Some(e)=>e.target.0<a.0@.len() && b.0@==a.0@.update(e.target.0 as int,
                    if e.inputs@.len()>0 {Ingress::Via(InstanceId(s.0),s.1)}
                    else {let prior=a.0@[e.target.0 as int]; if prior is Dormant {Ingress::Local} else {prior}})
            }
        ensures Self::selected(f,seen.insert(s),b)
    { reveal(Tables::selected); }
    spec fn frontier(f:Frames,c:Code,r:usize,a:Activity,q:Seq<u32>,scanned:ISet<Site>,ok:bool)->bool {
        let x=a@;
        &&& x.len()==f.items@.len() && q.no_duplicates()
        &&& forall |j:int| 0<=j<q.len() ==> #[trigger] q[j]<x.len()
        &&& forall |i:u32| i<x.len() ==> (#[trigger] q.contains(i) == x[i as int])
        &&& forall |i:u32| i<r ==> #[trigger] x[i as int]
        &&& forall |i:u32| i<x.len() && #[trigger] x[i as int] ==> f.graph(c).necessary(r,i)
        &&& forall |s:Site| #[trigger] scanned.contains(s) && f.edges@.contains_key(s)
            ==> x[f.edges@[s].target.0 as int]
        &&& ok == scanned.subset_of(f.edges@.dom())
        &&& Self::selected(f,scanned,a)
    }
}
impl ApplicationStep {
    #[verifier::opaque]
    spec fn sends(self,address:u32,a:Tables,b:Tables,r:Reader,id:InstanceId,v:Invocation,t:&TypeTable,start:Facts,rows:Transfer,y:Facts,edge:Edge)->bool {
        let w=self.entered;
        let f=self.names.objects@;
        let k=id.0 as int;
        let c=b.cells@[k];
        let x=crate::packet::reply(f,a.cells@[r.0.0 as int].group,c.names.objects@.len(),address);
        &&& self.key.captures(rows,self.names,v.inputs(v.length()),0,r)
        &&& self.key.rooted(0,f)
        &&& edge.target==id && edge.inputs@==f
        &&& w.uses(v.template,self.names,self.key,id)
        &&& entered(a,w,id,t,*v.body,self.key,self.names,start,self.q)
        &&& c.formals==f.len()+1 && w.cells@[k].names.objects@.is_prefix_of(c.names.objects@)
        &&& self.reply.captures(rows,c.names,id.ports(),c.formals,r)
        &&& self.reply.rooted(w.cells@[k].names.objects@.len(),c.names.objects@)
        &&& address<FORMAL && x.len()<=u32::MAX
        &&& edge.fields@==self.reply.links(c.names,x,b.store)
        &&& self.exits@==v.exits() && self.reply.sent(r.0,Some(self.exits),c.names,x,b.store,self.q,y)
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
    spec fn exchange(rows:Transfer,y:Facts,address:u32,a:Tables,b:Tables,r:Reader,id:InstanceId,v:Invocation,t:&TypeTable,q:Facts,edge:Edge)->bool {
        exists |e:ApplicationStep| #[trigger] e.sends(address,a,b,r,id,v,t,q,rows,y,edge)
    }
    spec fn delivered(self,h:Self,a:Tables,b:Tables,c:Code,g:Seq<usize>,r:Reader,t:&TypeTable)->bool {
        &&& match self.frames.edges@.get((r.0.0,r.1)) {
            None=>self.agenda@==h.agenda@,
            Some(e)=>{
                let id=e.target;
                let v=self.binding(c,r,id);
                let q=v.promise(h.agenda@);
                if self.recursive(r,g,id) {
                    e.inputs@.len()==0 && e.fields@.len()==0 && self.recurrence(a,r,id,v,t,q) && b.member(self.frames.items@,a.cells@[r.0.0 as int].group,v.template)==Some(id.0)
                } else {
                    self.frames.edges.offset((r.0.0,r.1)) matches Some(address) && Self::exchange(self.rows,self.agenda@,address,a,b,r,id,v,t,q,e)
                }
            }
        }
    }
}
spec fn candidate(s:Templates,i:InstanceId)->int {s[i.0 as int].0 as int}
}
