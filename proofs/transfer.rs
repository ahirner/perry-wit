use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::site::{Action,Operation,Route,Wire,Crossing};
use crate::root::RegisterPlan;
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {crate::index::distinct,crate::index::unrelated,crate::law::charge,crate::law::after,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
use crate::index::chooses;
use crate::contexts::derived;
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
    spec fn supports<I:Interner>(self,t:&TypeTable,x:Context)->bool {
        x.via matches Some((_,_,v)) ==> forall |a:RegisterPlan| #[trigger] v@.contains(a) ==> a.authorized::<I>(self.0,t)
    }
    spec fn unique_heap(self,t:&TypeTable,x:Slot)->bool {
        crate::index::evidence(crate::index::published(self.0,x)) matches Evidence::One(v) && v.origin is Object &&
            (t.form(v.ty) is RecordLiteral || t.form(v.ty) is ListLiteral)
    }
    spec fn routes(self,d:&Dispatch,w:Seq<Context>,x:InstanceId,v:FramePlan,xs:Seq<usize>)->bool {
        forall |j:int| 0<=j<xs.len() ==> {
            let u=#[trigger] xs[j] as int;
            u<w.len() && w[u].key(self.0,d)==d.request(self.0,x,j as usize,v.registers@)
        }
    }
    spec fn meets(self,d:&Dispatch,c:Context,v:FramePlan)->bool {
        let n=d.summary(c.actor.0 as int).arity as int;
        let key=c.key(self.0,d);
        &&& key.0==c.actor.0 && key.1.len()==n+1
        &&& key.1[n] matches Some(h) ==> v.result.storage==h
        &&& forall |k:int| 0<=k<n ==> (#[trigger] key.1[k] matches Some(h) ==> v.registers@[k].site.storage==h)
    }
    spec fn result_at<I:Interner>(self,d:&Dispatch,x:Context,out:FramePlan,v:RegisterPlan,k:bool)->bool {
        let i=x.actor.0 as int;
        let dst=(out.owner.env())(Place::Result);
        let c=d.summary(i).contract;
        let t=d.types;
        let at=x.output(self.0,d);
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let n=requirement(c);
            &&& chooses::<I>(self.0,at,t,n,v,k)
            &&& out.result==v.site.command(dst,Action::Cast,true)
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
        &&& out.receiver==self.receiver(d,x,out.registers@.len() as int)
        &&& out.captures@.len()==d.summary(i).bindings@.len()
        &&& forall |j:int| 0<=j<out.captures@.len() ==> d.summary(i).bindings@[j].selects(self.0,t,x.actor,#[trigger] out.captures@[j])
        &&& self.planned::<I>(d,x,inputs(c,t),d.summary(i).requests@,t,out.registers@)
        &&& exists |k:bool,v:RegisterPlan| #[trigger] self.result_at::<I>(d,x,out,v,k)
    }
}
impl Transfer {
    spec fn crosses(self,d:&Dispatch,e:&Emission,w:Seq<Context>,b:Bodies,i:u32,j:usize)->bool {
        let from=InstanceId(i);
        let to=e.target(i as int,j as int);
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
        &&& forall |k:int| 0<=k<c.site.arguments@.len() && k<c.body.arity ==> {
            let a=#[trigger] c.site.arguments@[k];
            let f=k as u32;
            self.observed().unique_heap(d.types,caller.at(a)) && self.observed().unique_heap(d.types,callee.at(f)) ==>
                b.has(from) && b.has(to) && a<b.chosen(from).registers@.len() && f<b.chosen(to).registers@.len() &&
                b.chosen(from).registers@[a as int].site.storage==b.chosen(to).registers@[f as int].site.storage
        }
    }
    spec fn congruent(self,d:&Dispatch,e:&Emission,w:Seq<Context>,b:Bodies)->bool {
        forall |i:u32,j:usize| #[trigger] e.site(i as int,j as int) ==> self.crosses(d,e,w,b,i,j)
    }
    pub(super) closed spec fn handoff<I:Interner>(self,d:&Dispatch,e:&Emission,b:Bodies,roots:usize)->bool {
        exists |w:Seq<Context>| {
            &&& crate::contexts::starts(w,roots)
            &&& #[trigger] e.presents(d,w)
            &&& self.congruent(d,e,w,b) && derived(self.index@,d,w)
            &&& forall |i:u32| i<d.frames.items@.len() && d.frames.active@[i as int] ==> #[trigger] e.frames.groups@.contains_key(i)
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
    spec fn staged<I:Interner>(self,d:&Dispatch,w:Seq<Context>,a:Seq<Layout>,ps:Shapes)->bool {
        &&& ps.len()==a.len()<=w.len()
        &&& forall |i:int| #![trigger ps[i]] #![trigger a[i]] 0<=i<a.len() ==> {
            let from=w[i].actor;
            let plan=ps[i];
            let shape=a[i];
            &&& shape.template==d.frames.items@[from.0 as int] && plan.owner.0==i
            &&& self.observed().delivered::<I>(d,w[i],plan)
            &&& self.observed().meets(d,w[i],plan)
            &&& self.observed().routes(d,w,from,plan,shape.calls@)
            &&& shape.calls@.len()==d.summary(from.0 as int).calls@.len()
        }
    }
    proof fn rebase<I:Interner>(self,d:&Dispatch,e:&Emission,w:Contexts,ps:Shapes)
        requires d.ready(),d.code==e.code,d.types==e.types,
            w.valid(),derived(self.index@,d,w.nodes@),self.staged::<I>(d,w.nodes@,e.frames.items@,ps),e.frames.items@.len()==w.nodes@.len(),e.frames.groups==w.groups
        ensures e.ready(),e.presents(d,w.nodes@),e.selects(ps)
    {
        let v=e.frames.items@;
        assert forall |i:int| 0<=i<v.len() implies {
            let b=#[trigger] v[i];
            let u=w.nodes@[i].actor.0 as int;
            &&& w.nodes@[i].basis(d) && b.template==d.frames.items@[u] && b.safe(v.len())
            &&& b.template.index()<e.code@.len() && b.calls@.len()==e.summary(i).calls@.len() && e.summary(i).defined()
            &&& ps[i].owner.0==i && ps[i].aligned(e)
        } by {
            let u=w.nodes@[i].actor.0 as int;
            assert(w.nodes@[i].basis(d));
            assert(d.frames.items@[u].index()<d.code@.len());
            assert(e.summary(i)==d.summary(u));
            assert(ps[i].aligned(e));
        }
    }
}

use crate::instances::{Shapes,live,Viewpoint};
impl Emission<'_> {
    spec fn site(self,i:int,j:int)->bool {
        0<=i<self.frames.items@.len() && 0<=j<self.summary(i).calls@.len()
    }
    spec fn presents(self,d:&Dispatch,w:Seq<Context>)->bool {
        let v=self.frames.items@;
        &&& v.len()==w.len() && crate::contexts::located(w,self.frames.groups@)
        &&& forall |i:int| live(v,i) ==> (#[trigger] w[i]).basis(d) && v[i].template==d.frames.items@[w[i].actor.0 as int]
    }
    spec fn selects(self,ps:Shapes)->bool {
        let v=self.frames.items@;
        &&& ps.len()==v.len()
        &&& forall |i:int| live(v,i) ==> {let p=(#[trigger] ps[i]); p.owner.0==i && p.aligned(&self)}
    }
    spec fn bodies(self,v:Bodies,a:Shapes)->Seq<(u32,Viewpoint)> {
        v.plans@.map_values(|p:FramePlan| (self.frames.items@[p.owner.0 as int].template.0,self.frames.view_at(a,p.owner.0 as int)))
    }
    spec fn represents(self,v:Bodies,a:Shapes)->bool {
        &&& self.frames.graph() && self.frames.items@.len()==a.len()
        &&& forall |i:int| #![trigger a[i]] live(a,i) ==> {
            let p=v.chosen(InstanceId(i as u32));
            a[i].layout()==p.layout() && self.frames.view_at(a,i)==self.frames.view_at(a,p.owner.0 as int)
        }
    }
    pub(super) closed spec fn compact(self,v:Bodies)->bool {
        exists |a:Shapes| #[trigger] self.represents(v,a) && crate::requests::linear(self.bodies(v,a))
    }
}

impl Emission<'_> {
    spec fn picks(self,a:Shapes,c:Seq<usize>,p:Seq<usize>,v:Seq<FramePlan>)->bool {
        &&& forall |k:int| 0<=k<v.len() ==> {
            let b=#[trigger] v[k];
            let i=b.owner.0 as int;
            i<p.len() && live(a,i) && p[i]==k && c[i]==i && a[i]==b
        }
        &&& forall |i:int| live(a,i) && i<p.len() ==> {
            let j=#[trigger] p[i] as int;
            j<v.len() && v[j].owner.0==c[i]
        }
    }
}
impl Transfer {
    proof fn agree<I:Interner>(self,d:&Dispatch,e:&Emission,w:Contexts,ps:Shapes,b:Bodies)
        requires d.ready(),d.resolved(),self.certified(d),d.code==e.code,d.types==e.types,
            self.staged::<I>(d,w.nodes@,e.frames.items@,ps),e.presents(d,w.nodes@),e.ready(),e.planned(b),e.represents(b,ps)
        ensures self.congruent(d,e,w.nodes@,b)
    {
        assert forall |u:u32,j:usize| #[trigger] e.site(u as int,j as int)
            implies self.crosses(d,e,w.nodes@,b,u,j) by {
            let i=u as int;
            let x=w.nodes@[i].actor;
            let v=e.target(u as int,j as int);
            let k=v.0 as int;
            let h=w.nodes@[k];
            let p=ps[i];
            let start=b.chosen(InstanceId(u));
            let end=b.chosen(v);
            let a=e.frames.items@;
            assert(ps[i].layout()==start.layout());
            assert(a[i].safe(a.len()));
            assert(e.summary(i)==d.summary(x.0 as int));
            assert(a[i].calls@[j as int]==k);
            assert(h.key(self.index@,d)==d.request(self.index@,x,j,p.registers@));
            assert(self.observed().meets(d,h,ps[k]));
            assert(d.assigned(x.0,j));
            assert(h.actor==d.frames.targets@[(x.0,j)]);
            assert(d.summary(h.actor.0 as int)==e.summary(k));
            assert(ps[k].layout()==end.layout());
            let c=d.at(x.0 as int,j as int);
            let r=c.site.result as int;
            assert(p.layout().1[r]==p.registers@[r].site.storage);
            assert(start.layout().1[r]==start.registers@[r].site.storage);
            assert(start.aligned(e));
            assert(r<start.registers@.len());
            assert(end.aligned(e));
            assert forall |l:int| 0<=l<c.site.arguments@.len() && l<c.body.arity implies {
                let arg=#[trigger] c.site.arguments@[l];
                self.observed().unique_heap(d.types,x.at(arg)) && self.observed().unique_heap(d.types,h.actor.at(l as u32)) ==>
                    b.has(InstanceId(u)) && b.has(v) && arg<start.registers@.len() && l<end.registers@.len() &&
                    start.registers@[arg as int].site.storage==end.registers@[l].site.storage
            } by {
                let arg=c.site.arguments@[l] as int;
                assert(arg<start.registers@.len() && l<end.registers@.len());
                assert(start.layout().1[arg]==start.registers@[arg].site.storage);
                assert(p.layout().1[arg]==p.registers@[arg].site.storage);
                assert(end.layout().1[l]==end.registers@[l].site.storage);
                assert(ps[k].layout().1[l]==ps[k].registers@[l].site.storage);
                assert(h.key(self.index@,d).1[l]==d.request(self.index@,x,j,p.registers@).1[l]);
            }
        }
    }
    proof fn cover(self,d:&Dispatch,e:&Emission,w:Seq<Context>,b:Bodies,roots:usize)
        requires d.ready(),d.resolved(),roots<=d.frames.items@.len(),d.frames.wired(d.code@),d.frames.reachable(d.code@,roots,d.frames.active@),
            d.code==e.code,e.ready(),crate::contexts::starts(w,roots),e.presents(d,w),self.congruent(d,e,w,b)
        ensures forall |i:u32| i<d.frames.items@.len() && d.frames.active@[i as int] ==> #[trigger] e.frames.groups@.contains_key(i)
    {
        let n=d.frames.items@.len();
        reveal(crate::contexts::located);
        let f=e.frames.groups@;
        let absent=Seq::new(n,|i:int| !f.contains_key(i as u32));
        assert forall |i:int| 0<=i<roots implies !#[trigger] absent[i] by {
            assert(w[i].actor==InstanceId(i as u32));
            assert(f.contains_key(i as u32));
        }
        assert forall |i:u32,j:usize| i<n && j<d.summary(i as int).calls@.len()
            && #[trigger] d.frames.targets@.contains_key((i,j))
            && absent[d.frames.targets@[(i,j)].0 as int] implies absent[i as int] by {
            if f.contains_key(i) {
                let u=f[i]@[0].0;
                let v=e.target(u as int,j as int);
                assert(w[u as int].actor==InstanceId(i));
                assert(e.summary(u as int)==d.summary(i as int));
                assert(e.site(u as int,j as int));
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
    proof fn project(self,d:&Emission,a:Shapes,c:Seq<usize>,v:Bodies)
        requires d.ready(),d.selects(a),d.frames.graph(),d.frames.quotient(a,c),
            v.positions@.len()==a.len(),d.picks(a,c,v.positions@,v.plans@)
        ensures d.planned(v),d.compact(v),d.represents(v,a),
            forall |k:int| 0<=k<v.plans@.len() ==> a[v.plans@[k].owner.0 as int]==#[trigger] v.plans@[k]
    {
        let f=*d.frames;
        assert forall |k:int| 0<=k<v.plans@.len() implies a[v.plans@[k].owner.0 as int]==#[trigger] v.plans@[k] by {
            let i=v.plans@[k].owner.0 as int;
            assert(a[i]==v.plans@[k]);

        }
        assert forall |i:int| live(a,i) implies {
            let p=#[trigger] v.chosen(InstanceId(i as u32));
            &&& v.has(InstanceId(i as u32)) && f.items@[p.owner.0 as int].template==f.items@[i].template
            &&& a[i].layout()==p.layout() && f.view_at(a,i)==f.view_at(a,p.owner.0 as int)
        } by {
            let r=c[i] as int;
            assert(v.positions@[i]<v.plans@.len());
            assert(f.key(a,c,r)==f.key(a,c,i));
            assert(a[r]==v.plans@[v.positions@[i] as int]);
            assert(d.summary(i)==d.summary(r));
            assert(a[i].layout()==a[r].layout());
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
