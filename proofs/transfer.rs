use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::site::{Action,Operation,Route,Wire,Crossing};
use crate::root::RegisterPlan;
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {crate::index::distinct,crate::index::unrelated,crate::law::charge,crate::law::after,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
use crate::index::chooses;
use crate::contexts::{children,derived};
use crate::index::{partners,deliveries};
spec fn work(t:&TypeTable,s:History,success:bool)->nat {
    crate::law::total(crate::law::arrivals(s),|a:(History,Fact)|
        if success {deliveries(a.0,a.1,t)} else {partners(a.0,a.1,t).len()})
}
pub(super) open spec fn listeners(m:Map<Bucket,Vec<Reader>>)->ISet<(Node,Reader)> {
    ISet::new(|x:(Node,Reader)|m.contains_key(x.0.bucket()) && m[x.0.bucket()]@.contains(x.1))
}
pub(super) open spec fn watched(m:Map<Bucket,Vec<Reader>>,r:Reader)->bool {
    exists |k:Node| listeners(m).contains((k,r))
}
impl Transfer {
    pub(super) open spec fn history(self)->History { self.index@ }
    pub(super) open spec fn facts(self)->Facts { facts(self.history()) }
    pub(super) open spec fn watchers(self)->ISet<(Node,Reader)> {
        listeners(self.readers@)
    }
    pub(super) open spec fn steady(self,z:Self)->bool {
        &&& self.history()==z.history()
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t)
        &&& self.watchers()<=z.watchers()
    }
    pub(super) open spec fn valid(self,t:&TypeTable)->bool {
        &&& self.ready.sound() && self.index.valid(t) && hash_map_inv(&self.readers)
        &&& forall |k:Bucket| self.readers@.contains_key(k) ==> (#[trigger] self.readers@[k])@.no_duplicates()
    }
    spec fn cost(self,z:Self,budget:nat,remaining:nat,t:&TypeTable)->bool {
        let extra=z.index.reads().len()+work(t,self.index@,false)-self.index.reads().len()-work(t,z.index@,false);
        &&& self.index@.is_prefix_of(z.index@)
        &&& z.index.probes()+work(t,self.index@,true)+remaining==self.index.probes()+work(t,z.index@,true)+budget
        &&& extra==0
    }
    pub(super) open spec fn pending(self)->ISet<Reader>{self.ready@}
    pub(super) open spec fn jobs(self)->nat{self.ready.order().len()}
    pub(super) open spec fn at(self,i:Slot)->Evidence{crate::index::evidence(crate::index::published(self.history(),i))}
    pub(super) open spec fn looked(self,z:Self,i:Slot,r:Evidence)->bool {
        self.index@==z.index@ && self.readers==z.readers && self.ready==z.ready && r==self.at(i)
    }
    pub(super) open spec fn subscribed(self,z:Self,i:Node,r:Reader)->bool {
        &&& self.index==z.index && self.ready==z.ready
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t)
        &&& z.watchers()==self.watchers().insert((i,r))
    }
    pub(super) open spec fn can_take(self)->bool { self.ready.sound() }
    pub closed spec fn initial(self)->bool { self.history()==Seq::empty() && (forall |t:&TypeTable| #[trigger] self.start(t)) && self.ready@ =~= ISet::empty() }
    pub(super) proof fn begin(self,t:&TypeTable) requires self.initial() ensures self.history()==Seq::empty(),self.start(t) {}
    pub(super) open spec fn listens(self,i:Node,r:Reader)->bool {
        (self.readers@.contains_key(i.bucket()) && self.readers@[i.bucket()]@.contains(r))
    }
    pub(super) open spec fn alerts(self,z:Self)->bool {
        forall |i:Node,r:Reader| #[trigger] self.listens(i,r) ==>
            z.listens(i,r) && (z.pending().contains(r) || crate::index::history(self.history(),i)==crate::index::history(z.history(),i))
    }
    pub(super) open spec fn informs(self,z:Self)->bool {
        self.alerts(z) && self.readers==z.readers && self.ready@<=z.ready@
            && self.history().is_prefix_of(z.history())
            && (self.history()==z.history() ==> self.ready==z.ready)
            && (forall |r:Reader| #[trigger] z.ready@.contains(r) ==> self.ready@.contains(r)
                || watched(self.readers@,r))
    }
    pub(super) open spec fn start(self,t:&TypeTable)->bool { self.valid(t) && closed(t,self.facts()) }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.valid(t) && self.informs(z) && self.cost(z,q.size(),0,t) && incremental(t,self.facts(),q@,z.facts())
            && crate::index::once(z.index@,t,self.index@.len() as int)
    }
    pub(super) open spec fn scheduled(self,z:Self,out:Option<Reader>)->bool {
        &&& self.index==z.index && self.readers==z.readers
        &&& forall |t:&TypeTable| #[trigger] self.valid(t) ==> z.valid(t)
        &&& z.facts() =~= self.facts() && z.ready.sound() && self.ready.fifo(z.ready,out)
    }

}
impl FramePlan {
    /// Every declared crossing checks its own operand, even for an identity function.
    spec fn validates(self,c:Option<crate::root::Contract>,t:&TypeTable)->bool {
        match (c,self.boundary) {
            (Some(w),Some((s,_)))=>{
                let inputs=t.members(w.params);
                &&& self.at_wire(Wire::Result)==Some(Crossing{port:Wire::Result,value:(self.owner.env())(Place::Result),
                    contract:w.result,source:self.result.storage,target:s.result})
                &&& forall |i:usize| #[trigger] self.at_wire(Wire::Parameter(i))==
                    if i<inputs.len() {Some(Crossing{port:Wire::Parameter(i),value:self.owner.at(i as u32),
                        contract:inputs[i as int],source:s.params@[i as int],target:self.registers@[i as int].site.storage})}
                    else {None}
            },
            (None,None)=>true,
            _=>false,
        }
    }
}
spec fn request(p:Seq<Ty>,i:int,x:Ty)->Need {
    if i<p.len() {Need::Wit(p[i])} else if x==Ty::OPEN {Need::Store} else {Need::Guest(x)}
}
spec fn inputs(c:Option<crate::root::Contract>,t:&TypeTable)->Seq<Ty> {
    match c {Some(w)=>t.members(w.params),None=>seq![]}
}
spec fn requirement(x:Option<crate::root::Contract>)->Need {match x {Some(w)=>Need::Wit(w.result),None=>Need::Store}}
struct Observations(History);
impl Transfer {
    spec fn observed(self)->Observations { Observations(self.index@) }
}
impl Observations {
    spec fn receiver(self,d:&Dispatch,o:Context,n:int)->Option<crate::engine::relation::OriginId> {
        match crate::index::evidence(crate::index::published(self.0,o.at(self.0,d,0))) {
            Evidence::One(Value {origin:Provenance::Object(id),..}) if n>0=>Some(id),
            _=>None,
        }
    }
    spec fn unique(self,i:Slot,y:Ty)->bool { crate::index::evidence(crate::index::published(self.0,i)) matches Evidence::One(x) && x.ty==y }
    spec fn planned<I:Interner>(self,d:&Dispatch,o:Context,p:Seq<Ty>,s:Seq<Ty>,t:&TypeTable,v:Seq<RegisterPlan>)->bool {
        s.len()==v.len() && forall |i:int| 0<=i<s.len() ==> {
            let candidate= #[trigger] v[i];
            let n=request(p,i,s[i]);
            let at=o.at(self.0,d,i as u32);
            candidate.addressing.valid() && (exists |k:bool| #[trigger] chooses::<I>(self.0,at,t,n,candidate,k))
        }
    }
    spec fn unique_heap(self,t:&TypeTable,x:Slot)->bool {
        crate::index::evidence(crate::index::published(self.0,x)) matches Evidence::One(v) && v.origin is Object &&
            (t.form(v.ty) is RecordLiteral || t.form(v.ty) is ListLiteral)
    }
    spec fn expected(self,d:&Dispatch,from:InstanceId,j:int,p:FramePlan)->crate::contexts::Key {
        let c=d.at(from.0 as int,j);
        let to=d.frames.targets@[(from.0,j as usize)];
        let r=c.site.result;
        (to.0,if !c.body.asynchronous && self.unique_heap(d.types,(to.env())(Place::Result)) && self.unique_heap(d.types,from.at(r))
            {Some(p.registers@[r as int].site.storage)} else {None})
    }
    spec fn routes(self,d:&Dispatch,w:Seq<Context>,from:InstanceId,p:FramePlan,xs:Seq<usize>)->bool {
        forall |j:int| 0<=j<xs.len() ==> {
            let u=#[trigger] xs[j] as int;
            u<w.len() && w[u].key()==self.expected(d,from,j,p)
        }
    }
    spec fn result_at<I:Interner>(self,d:&Dispatch,x:Context,out:FramePlan,v:RegisterPlan,k:bool)->bool {
        let i=x.actor.0 as int;
        let dst=(out.owner.env())(Place::Result);
        let c=d.summary(i).contract;
        let t=d.types;
        let at=match x.result {Some(v)=>v.slot,None=>(x.actor.env())(Place::Result)};
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let n=requirement(c);
            &&& chooses::<I>(self.0,at,t,n,v,k)
            &&& out.result==match x.result {
                Some(r)=>crate::site::Decision{storage:r.layout,..v.site}.command(dst,Action::Cast,true),
                None=>v.site.command(dst,Action::Cast,true),
            }
            &&& out.result.operation==Operation::Alias(dst)
            &&& match c {
            None=>out.boundary is None,
            Some(w)=>out.boundary matches Some((p,mode)) && {
                &&& t.members(w.params).len()<=out.registers@.len() && p.declared::<I>(t,t.members(w.params),w.result) && out.result.route==Route::Validate(w.result)
                &&& (mode is Identity)==(k && self.unique(at,w.result) && (t.form(w.result) matches TyKind::Fixed(Aggregate::Array(y)) ==>
                    self.unique(el,y) && (crate::index::evidence(crate::index::published(self.0,at)) matches Evidence::One(x) && x.origin is Object)))
            },
        }
    }
    spec fn delivered<I:Interner>(self,d:&Dispatch,x:Context,out:FramePlan)->bool {
        let i=x.actor.0 as int;
        let c=d.summary(i).contract;
        let t=d.types;
        &&& out.validates(c,t)
        &&& x.result matches Some(r) ==> out.result.storage==r.layout
        &&& out.receiver==self.receiver(d,x,out.registers@.len() as int)
        &&& out.captures@.len()==d.summary(i).bindings@.len()
        &&& forall |j:int| 0<=j<out.captures@.len() ==> d.summary(i).bindings@[j].selects(self.0,t,x.actor,#[trigger] out.captures@[j])
        &&& self.planned::<I>(d,x,inputs(c,t),d.summary(i).requests@,t,out.registers@)
        &&& exists |k:bool,v:RegisterPlan| #[trigger] self.result_at::<I>(d,x,out,v,k)
    }
}
impl Transfer {
    spec fn crosses(self,d:&Dispatch,e:&Dispatch,w:Seq<Context>,b:Bodies,i:u32,j:usize)->bool {
        let from=InstanceId(i);
        let to=e.frames.targets@[(i,j)];
        let caller=w[i as int].actor;
        let callee=w[to.0 as int].actor;
        let c=d.at(caller.0 as int,j as int);
        let r=c.site.result;
        let source=(callee.env())(crate::relation::Place::Result);
        let target=caller.at(r);
        &&& self.linked(d,caller.0,j) && d.frames.targets@[(caller.0,j)]==callee
        &&& e.at(i as int,j as int).template==c.template
        &&& !c.body.asynchronous && self.observed().unique_heap(d.types,source) && self.observed().unique_heap(d.types,target) ==>
                b.has(from) && b.has(to) && r<b.chosen(from).registers@.len() &&
                b.chosen(to).result.storage==b.chosen(from).registers@[r as int].site.storage
    }
    spec fn congruent(self,d:&Dispatch,e:&Dispatch,w:Seq<Context>,b:Bodies)->bool {
        forall |i:u32,j:usize| #[trigger] e.frames.valid_site(e.code@,i as int,j as int) ==> self.crosses(d,e,w,b,i,j)
    }
    pub(super) closed spec fn handoff<I:Interner>(self,d:&Dispatch,e:&Dispatch,b:Bodies,roots:usize)->bool {
        exists |w:Seq<Context>,a:Shapes| {
            &&& crate::contexts::starts(w,roots)
            &&& #[trigger] crate::contexts::maps(w,d,a,*e.frames,w.len() as int)
            &&& crate::contexts::connected(w,d,a)
            &&& self.congruent(d,e,w,b) && derived(self.index@,d,w)
            &&& forall |i:u32| i<d.frames.items@.len() && d.frames.active@[i as int] ==> #[trigger] e.frames.first@.contains_key(i)
            &&& forall |i:int| 0<=i<b.plans@.len() ==> {
                let p=#[trigger] b.plans@[i];
                self.observed().delivered::<I>(d,w[p.owner.0 as int],p)
            }
        }
    }
    pub(super) open spec fn certified(self,d:&Dispatch)->bool {
        forall |i:u32,j:usize| d.frames.valid_site(d.code@,i as int,j as int) &&
            #[trigger] d.frames.targets@.contains_key((i,j)) ==> self.linked(d,i,j)
    }
    pub(super) open spec fn target(self,t:&TypeTable,i:InstanceId,c:crate::body::Call)->Option<crate::TemplateId> {
        match c.callee { Some(k)=>Some(k), None=>self.at(i.at(c.inputs.arguments@[0])).callable(t) }
    }
    pub(super) open spec fn linked(self,d:&Dispatch,i:u32,j:usize)->bool{
        d.assigned(i,j) && self.target(d.types,InstanceId(i),d.summary(i as int).calls@[j as int])==Some(d.at(i as int,j as int).template)
    }
    spec fn staged<I:Interner>(self,d:&Dispatch,w:Seq<Context>,a:Shapes,ps:Draft)->bool {
        &&& ps.len()==a.len()<=w.len()
        &&& forall |i:int| #![trigger ps[i]] #![trigger a[i]] 0<=i<a.len() ==> {
            let from=w[i].actor;
            let plan=ps[i].unwrap();
            let shape=a[i].unwrap();
            &&& ps[i] is Some && a[i] is Some && plan.owner.0==i
            &&& self.observed().delivered::<I>(d,w[i],plan)
            &&& self.observed().routes(d,w,from,plan,shape.calls@)
            &&& shape.ports@==d.ports(from.0 as int,plan)
            &&& shape.calls@.len()==d.summary(from.0 as int).calls@.len()
        }
    }
    proof fn assembled<I:Interner>(self,d:&Dispatch,w:Contexts,a:Shapes,ps:Draft)
        requires w.bound(d),self.staged::<I>(d,w.nodes@,a,ps),a.len()==w.nodes@.len()
        ensures crate::contexts::connected(w.nodes@,d,a)
    {
        assert forall |i:int| 0<=i<w.nodes@.len() implies {
            let c=#[trigger] w.nodes@[i];
            let l=#[trigger] a[i];
            &&& c.basis(d)
            &&& l matches Some(x) && x.safe(w.nodes@.len()) && x.calls@.len()==d.summary(c.actor.0 as int).calls@.len()
        } by {
            assert(a[i] is Some);
            assert(a[i].unwrap().safe(w.nodes@.len()));
        }
    }
    proof fn rebase<I:Interner>(self,d:&Dispatch,e:&Dispatch,w:Contexts,a:Shapes,ps:Draft)
        requires d.ready(),d.code==e.code,d.types==e.types,
            w.bound(d),self.staged::<I>(d,w.nodes@,a,ps),a.len()==w.nodes@.len(),
            crate::contexts::maps(w.nodes@,d,a,*e.frames,a.len() as int)
        ensures e.ready(),e.resolved(),self.selects(e,a,ps),e.frames.graph(a)
    {
        let f=e.frames;
        self.assembled::<I>(d,w,a,ps);
        assert forall |i:int| 0<=i<f.items@.len() implies (#[trigger] f.items@[i]).index()<e.code@.len() by {
            let k=w.nodes@[i].actor;
            assert(k.0<d.frames.items@.len());
            assert(d.frames.items@[k.0 as int].index()<d.code@.len());
        }
        assert forall |i:u32,j:usize| f.valid_site(e.code@,i as int,j as int) implies #[trigger] e.assigned(i,j) by {
            let l=a[i as int].unwrap();
            assert(e.summary(i as int)==d.summary(w.nodes@[i as int].actor.0 as int));
            assert(f.targets@.contains_key((i,j)));
            assert(l.calls@[j as int]<w.nodes@.len());
            assert(f.active@[l.calls@[j as int] as int]);
        }
        assert forall |i:int| #![trigger ps[i]] #![trigger a[i]] 0<=i<a.len() implies {
            let plan=ps[i];
            let l=a[i];
            &&& l.is_some()==e.frames.active@[i] && plan.is_some()==l.is_some()
            &&& l matches Some(x) ==> plan.unwrap().owner.0==i && plan.unwrap().aligned(e) && e.layout(i,x,plan.unwrap())
        } by {
            let b=ps[i].unwrap();
            let u=w.nodes@[i].actor.0 as int;
            assert(e.summary(i)==d.summary(u));
            assert(e.ports(i,b)==d.ports(u,b));
            assert forall |k:int| 0<=k<a[i].unwrap().calls@.len() implies
                #[trigger] a[i].unwrap().calls@[k]==e.frames.targets@[(i as u32,k as usize)].0 by {
                assert(k<usize::MAX);
                assert(e.frames.targets@.contains_key((i as u32,k as usize)));
            }
            assert(b.aligned(e));
        }
        self.graph(e,a,ps);
    }
    spec fn selects(self,d:&Dispatch,a:Shapes,ps:Draft)->bool {
        &&& ps.len()==a.len()
        &&& forall |i:int| #![trigger ps[i]] #![trigger a[i]] 0<=i<a.len() ==> {
            let plan=ps[i];
            let l=a[i];
            &&& l.is_some()==d.frames.active@[i] && plan.is_some()==l.is_some()
            &&& l matches Some(x) ==> plan.unwrap().owner.0==i && plan.unwrap().aligned(d) && d.layout(i,x,plan.unwrap())
        }
    }
}

use crate::instances::{live,Viewpoint};
type Shapes=Seq<Option<Layout>>;
type Draft=Seq<Option<FramePlan>>;
impl Dispatch<'_> {
    spec fn ports(self,i:int,p:FramePlan)->Seq<crate::TypeHandle> {
        let b=self.summary(i);
        (b.parameters@.map_values(|r:u32|p.registers@[r as int].site.storage)
        + b.links@.map_values(|l:crate::body::Link|p.registers@[l.local as int].site.storage)).push(p.result.storage)+b.calls@.map_values(|c:crate::body::Call|p.registers@[c.inputs.result as int].site.storage)
    }
    spec fn edges(self,i:int,xs:Seq<usize>)->bool {
        forall |k:int| 0<=k<xs.len() ==> #[trigger] xs[k]==self.frames.targets@[(i as u32,k as usize)].0
    }
    spec fn layout(self,i:int,x:Layout,p:FramePlan)->bool {
        &&& x.ports@==self.ports(i,p)
        &&& x.calls@.len()==self.summary(i).calls@.len() && self.edges(i,x.calls@)
    }
    spec fn bodies(self,v:Bodies,a:Shapes)->Seq<(u32,Viewpoint)> {
        v.plans@.map_values(|p:FramePlan| (self.frames.items@[p.owner.0 as int].0,self.frames.view_at(a,p.owner.0 as int)))
    }
    spec fn represents(self,v:Bodies,a:Shapes)->bool {
        &&& self.frames.graph(a)
        &&& forall |i:int| live(a,i) ==> {
            let p=#[trigger] v.chosen(InstanceId(i as u32));
            self.layout(i,a[i].unwrap(),p) && self.frames.view_at(a,i)==self.frames.view_at(a,p.owner.0 as int)
        }
    }
    pub(super) closed spec fn compact(self,v:Bodies)->bool {
        exists |a:Shapes| #[trigger] self.represents(v,a) && crate::requests::linear(self.bodies(v,a))
    }
}

impl Dispatch<'_> {
    spec fn picks(self,a:Shapes,ps:Draft,c:Seq<usize>,p:Seq<usize>,v:Seq<FramePlan>)->bool {
        &&& forall |k:int| 0<=k<v.len() ==> {
            let b=#[trigger] v[k];
            let i=b.owner.0 as int;
            i<p.len() && live(a,i) && p[i]==k && c[i]==i && ps[i]==Some(b)
        }
        &&& forall |i:int| live(a,i) && i<p.len() ==> {
            let j=#[trigger] p[i] as int;
            j<v.len() && v[j].owner.0==c[i]
        }
    }
}
impl Transfer {
    proof fn agree<I:Interner>(self,d:&Dispatch,e:&Dispatch,w:Contexts,a:Shapes,ps:Draft,b:Bodies)
        requires d.ready(),d.resolved(),self.certified(d),d.code==e.code,d.types==e.types,
            w.bound(d),self.staged::<I>(d,w.nodes@,a,ps),a.len()==w.nodes@.len(),
            crate::contexts::maps(w.nodes@,d,a,*e.frames,a.len() as int),
            e.ready(),e.resolved(),e.planned(b),self.selects(e,a,ps),e.represents(b,a)
        ensures self.congruent(d,e,w.nodes@,b)
    {
        assert forall |u:u32,j:usize| #[trigger] e.frames.valid_site(e.code@,u as int,j as int)
            implies self.crosses(d,e,w.nodes@,b,u,j) by {
            let i=u as int;
            let x=w.nodes@[i].actor;
            let v=e.frames.targets@[(u,j)];
            let k=v.0 as int;
            let h=w.nodes@[k];
            let p=ps[i].unwrap();
            let start=b.chosen(InstanceId(u));
            let end=b.chosen(v);
            assert(e.assigned(u,j));
            assert(a[i] is Some && a[k] is Some);
            assert(e.summary(i)==d.summary(x.0 as int));
            assert(e.frames.targets@.contains_key((u,j)));
            assert(a[i].unwrap().calls@[j as int]==k);
            assert(h.key()==self.observed().expected(d,x,j as int,p));
            assert(d.assigned(x.0,j));
            assert(h.actor==d.frames.targets@[(x.0,j)]);
            assert(d.summary(h.actor.0 as int)==e.summary(k));
            assert(e.ports(i,p)==e.ports(i,start));
            assert(e.ports(k,ps[k].unwrap())==e.ports(k,end));
            let c=d.at(x.0 as int,j as int);
            let r=c.site.result as int;
            let z=e.summary(i).parameters@.len()+e.summary(i).links@.len();
            let y=e.summary(k).parameters@.len() as int+e.summary(k).links@.len();
            assert(e.ports(i,start)[z+1+j]==start.registers@[r].site.storage);
            assert(e.ports(i,p)[z+1+j]==p.registers@[r].site.storage);
            assert(e.ports(k,end)[y]==end.result.storage);
            assert(e.ports(k,ps[k].unwrap())[y]==ps[k].unwrap().result.storage);
            assert(start.aligned(e));
            assert(r<start.registers@.len());
        }
    }
    proof fn cover(self,d:&Dispatch,e:&Dispatch,w:Seq<Context>,a:Shapes,b:Bodies,roots:usize)
        requires d.ready(),d.resolved(),roots<=d.frames.items@.len(),d.frames.wired(d.code@),d.frames.reachable(d.code@,roots,d.frames.active@),
            d.code==e.code,e.ready(),e.resolved(),crate::contexts::starts(w,roots),crate::contexts::connected(w,d,a),
            crate::contexts::maps(w,d,a,*e.frames,w.len() as int),self.congruent(d,e,w,b)
        ensures forall |i:u32| i<d.frames.items@.len() && d.frames.active@[i as int] ==> #[trigger] e.frames.first@.contains_key(i)
    {
        let n=d.frames.items@.len();
        let f=e.frames.first@;
        let absent=Seq::new(n,|i:int| !f.contains_key(i as u32));
        assert forall |i:int| 0<=i<roots implies !#[trigger] absent[i] by {
            assert(w[i].actor==InstanceId(i as u32));
            assert(f.contains_key(i as u32));
        }
        assert forall |i:u32,j:usize| i<n && j<d.summary(i as int).calls@.len()
            && #[trigger] d.frames.targets@.contains_key((i,j))
            && absent[d.frames.targets@[(i,j)].0 as int] implies absent[i as int] by {
            if f.contains_key(i) {
                let u=f[i].0;
                let v=e.frames.targets@[(u,j)];
                assert(w[u as int].actor==InstanceId(i));
                assert(e.summary(u as int)==d.summary(i as int));
                assert(e.frames.valid_site(e.code@,u as int,j as int));
                assert(e.assigned(u,j));
                assert(self.crosses(d,e,w,b,u,j));
                assert(w[v.0 as int].actor==d.frames.targets@[(i,j)]);
                assert(f.contains_key(w[v.0 as int].actor.0));
            }
        }
        assert(d.frames.free(d.code@,roots,n as int,0,absent));
        assert forall |i:u32| i<n && d.frames.active@[i as int] implies #[trigger] f.contains_key(i) by {
            assert(!absent[i as int]);
        }
    }
    proof fn graph(self,d:&Dispatch,a:Shapes,ps:Draft)
        requires d.ready(),d.resolved(),self.selects(d,a,ps),a.len()==d.frames.items@.len()
        ensures d.frames.graph(a)
    {
        assert forall |i:int| 0<=i<a.len() implies {
            let x=#[trigger] a[i];
            &&& x.is_some()==d.frames.active@[i]
            &&& x matches Some(l) ==> l.safe(a.len()) &&
                forall |j:int| 0<=j<l.calls@.len() ==> live(a,#[trigger] l.calls@[j] as int)
        } by {
            if live(a,i) {
                let l=a[i].unwrap();
                assert forall |j:int| 0<=j<l.calls@.len() implies live(a,#[trigger] l.calls@[j] as int) by {
                    assert(j<d.summary(i).calls@.len()<=usize::MAX);
                    assert(d.assigned(i as u32,j as usize));
                    assert(d.frames.active@[l.calls@[j] as int]);
                }
            }
        }
    }
    proof fn project(self,d:&Dispatch,a:Shapes,ps:Draft,c:Seq<usize>,v:Bodies)
        requires d.ready(),self.selects(d,a,ps),d.frames.graph(a),d.frames.quotient(a,c),
            v.positions@.len()==a.len(),d.picks(a,ps,c,v.positions@,v.plans@)
        ensures d.planned(v),d.compact(v),d.represents(v,a),
            forall |k:int| 0<=k<v.plans@.len() ==> ps[v.plans@[k].owner.0 as int]==Some(#[trigger] v.plans@[k])
    {
        let f=*d.frames;
        assert forall |k:int| 0<=k<v.plans@.len() implies ps[v.plans@[k].owner.0 as int]==Some(#[trigger] v.plans@[k]) by {
            let i=v.plans@[k].owner.0 as int;
            assert(ps[i]==Some(v.plans@[k]));
            assert(a[i] is Some);
        }
        assert forall |i:int| live(a,i) implies {
            let p=#[trigger] v.chosen(InstanceId(i as u32));
            &&& v.has(InstanceId(i as u32)) && f.items@[p.owner.0 as int]==f.items@[i]
            &&& d.layout(i,a[i].unwrap(),p) && f.view_at(a,i)==f.view_at(a,p.owner.0 as int)
        } by {
            let r=c[i] as int;
            assert(v.positions@[i]<v.plans@.len());
            assert(f.key(a,c,r)==f.key(a,c,i));
            assert(a[r] is Some);
            assert(ps[r]==Some(v.plans@[v.positions@[i] as int]));
            assert(d.summary(i)==d.summary(r));
            assert(d.layout(r,a[r].unwrap(),ps[r].unwrap()));
            assert(d.ports(i,ps[r].unwrap())==d.ports(r,ps[r].unwrap()));
            assert(a[i].unwrap().ports@==a[r].unwrap().ports@);
        }
        assert(d.represents(v,a));
        assert(d.planned(v));
        let ys=d.bodies(v,a);
        assert(ys.no_duplicates()) by {
            assert forall |i:int,j:int| 0<=i<ys.len() && 0<=j<ys.len() && i!=j implies
                #[trigger] ys[i]!=#[trigger] ys[j] by {
                let u=v.plans@[i].owner.0 as int;
                let w=v.plans@[j].owner.0 as int;
                assert(c[u]!=c[w]);
            }
        }
        crate::requests::charge_once(ys);
    }
}
}
