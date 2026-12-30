use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::site::{Route,Wire,Crossing};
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
            &&& out.result==v.site.command(dst,true)
            &&& out.result.value==dst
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
use crate::instances::{Shapes,live,Viewpoint,Label,observations};
    spec fn picks(a:Shapes,c:Seq<usize>,p:Seq<usize>,v:Seq<FramePlan>)->bool {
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
impl Bodies {
    spec fn system(self)->crate::law::System<int,int,Option<Label>> {
        observations(self.positions@.len(),|i:int|self.chosen(InstanceId(i as u32)))
    }
    spec fn bodies(self)->Seq<(u32,Viewpoint)> {
        self.plans@.map_values(|p:FramePlan| (p.template.0,self.system().view(p.owner.0 as int)))
    }
    pub(super) closed spec fn compact(self)->bool {
        crate::requests::linear(self.bodies())
    }
    spec fn represents(self,a:Shapes)->bool {
        &&& self.positions@.len()==a.len()
        &&& forall |k:int| live(self.plans@,k) ==> {
            let b=#[trigger] self.plans@[k];
            let i=b.owner.0 as int;
            live(a,i) && self.positions@[i]==k && a[i]==b
        }
        &&& forall |id:InstanceId| id.0<a.len() ==> {
            let i=id.0 as int;
            let p=#[trigger] self.chosen(id);
            &&& self.has(InstanceId(i as u32)) && p.template==a[i].template && p.layout()==a[i].layout()
            &&& self.system().view(i)==observations(a.len(),|j:int|a[j]).view(i)
        }
    }
}
impl Candidates {
    proof fn project(self,c:Seq<usize>,v:Bodies)
        requires self.graph(),self.items@.len()<=u32::MAX,self.stable(c),v.positions@.len()==self.items@.len(),
            picks(self.items@,c,v.positions@,v.plans@)
        ensures v.represents(self.items@),v.compact()
    {
        let a=self.items@;
        let m=self.system();
        let n=v.system();
        let r=|i:int,j:int| i == -1 && j == -1 || live(a,i) && live(a,j) && c[i]==c[j];
        assert forall |i:int,j:int| #[trigger] r(i,j) implies (m.see)(i)==(n.see)(j) &&
            forall |h:int| #[trigger] r((m.step)(i,h),(n.step)(j,h)) by {
            if live(a,i) {
                let x=a[i];
                let y=v.chosen(InstanceId(j as u32));
                assert(v.positions@[j]<v.plans@.len());
                assert(y==a[c[j] as int]);
                assert(self.key(c,i)==self.key(c,c[j] as int));
                assert(x.observation(c).len()==x.calls@.len() && y.observation(c).len()==y.calls@.len());
                assert forall |h:int| #[trigger] r((m.step)(i,h),(n.step)(j,h)) by {
                    if live(x.calls@,h) {assert(x.observation(c)[h]==y.observation(c)[h]);}
                }
            }
        }
        m.equivalent(n,r);
        assert forall |id:InstanceId| id.0<a.len() implies {
            let i=id.0 as int;
            let p=#[trigger] v.chosen(id);
            &&& v.has(InstanceId(i as u32)) && p.template==a[i].template && p.layout()==a[i].layout()
            &&& m.view(i)==n.view(i)
        } by {
            let i=id.0 as int;
            assert(v.positions@[i]<v.plans@.len());
            assert(r(i,i));
        }
        assert(v.represents(a));
        let ys=v.bodies();
        assert(ys.no_duplicates()) by {
            assert forall |i:int,j:int| 0<=i<ys.len() && 0<=j<ys.len() && i!=j implies
                #[trigger] ys[i]!=#[trigger] ys[j] by {
                let u=v.plans@[i].owner.0 as int;
                let w=v.plans@[j].owner.0 as int;
                assert(c[u]!=c[w]);
                assert(r(u,u) && r(w,w));
                assert(self.view_at(u)==ys[i].1 && self.view_at(w)==ys[j].1);
            }
        }
        crate::requests::charge_once(ys);
    }
}
impl Transfer {
    pub(super) open spec fn certified(self,d:&Dispatch)->bool {
        forall |i:u32,j:usize| d.frames.valid_site(d.code@,i as int,j as int) &&
            #[trigger] d.frames.edges@.contains_key((i,j)) ==> self.linked(d,i,j)
    }
    pub(super) open spec fn target(self,t:&TypeTable,i:InstanceId,c:crate::body::Call)->Option<crate::TemplateId> {
        match c.callee { Some(k)=>Some(k), None=>self.at(i.at(c.inputs.arguments@[0])).callable(t) }
    }
    pub(super) open spec fn linked(self,d:&Dispatch,i:u32,j:usize)->bool{
        d.assigned(i,j) && self.target(d.types,InstanceId(i),d.summary(i as int).calls@[j as int])==Some(d.at(i as int,j as int).template)
    }
    spec fn staged<I:Interner>(self,d:&Dispatch,w:Seq<Context>,ps:Shapes)->bool {
        &&& ps.len()<=w.len()
        &&& forall |i:int| #![trigger ps[i]] 0<=i<ps.len() ==> {
            let from=w[i].actor;
            let plan=ps[i];
            &&& plan.template==d.frames.items@[from.0 as int] && plan.owner.0==i
            &&& self.observed().delivered::<I>(d,w[i],plan)
            &&& self.observed().meets(d,w[i],plan)
            &&& self.observed().routes(d,w,from,plan,plan.calls@)
            &&& plan.calls@.len()==d.summary(from.0 as int).calls@.len()
        }
    }
    spec fn crosses(self,d:&Dispatch,ps:Shapes,w:Seq<Context>,b:Bodies,i:u32,j:usize)->bool {
        let from=InstanceId(i);
        let to=InstanceId(ps[i as int].calls@[j as int] as u32);
        let caller=w[i as int].actor;
        let callee=w[to.0 as int].actor;
        let c=d.at(caller.0 as int,j as int);
        let r=c.site.result;
        let source=(callee.env())(crate::relation::Place::Result);
        let target=caller.at(r);
        &&& self.linked(d,caller.0,j) && d.frames.edges@[(caller.0,j)].target==callee
        &&& b.chosen(to).template==c.template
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

    pub(super) closed spec fn handoff<I:Interner>(self,d:&Dispatch,b:Bodies,roots:usize)->bool {
        exists |w:Seq<Context>,ps:Shapes| {
            &&& crate::contexts::starts(w,roots) && crate::contexts::located(w,b.groups@)
            &&& ps.len()==w.len() && #[trigger] self.staged::<I>(d,w,ps)
            &&& b.represents(ps) && derived(self.index@,d,w)
            &&& forall |i:u32| i<d.frames.items@.len() && d.frames.active@[i as int] ==> #[trigger] b.groups@.contains_key(i)
            &&& forall |u:u32,j:usize| u<ps.len() && j<ps[u as int].calls@.len() ==> #[trigger] self.crosses(d,ps,w,b,u,j)
        }
    }
    proof fn reached<I:Interner>(self,d:&Dispatch,work:Contexts,ps:Shapes,roots:usize)
        requires d.ready(),d.resolved(),roots<=d.frames.items@.len(),d.frames.wired(d.code@),d.frames.reachable(d.code@,roots,d.frames.active@),
            work.valid(),derived(self.index@,d,work.nodes@),crate::contexts::starts(work.nodes@,roots),
            ps.len()==work.nodes@.len(),self.staged::<I>(d,work.nodes@,ps)
        ensures forall |i:u32| i<d.frames.items@.len() && d.frames.active@[i as int] ==> #[trigger] work.groups@.contains_key(i)
    {
        let n=d.frames.items@.len();
        reveal(crate::contexts::located);
        let w=work.nodes@;
        let f=work.groups@;
        let absent=Seq::new(n,|i:int| !f.contains_key(i as u32));
        assert forall |i:int| 0<=i<roots implies !#[trigger] absent[i] by {
            assert(w[i].actor==InstanceId(i as u32));
            assert(f.contains_key(i as u32));
        }
        assert forall |i:u32,j:usize| i<n && j<d.summary(i as int).calls@.len()
            && #[trigger] d.frames.edges@.contains_key((i,j))
            && absent[d.frames.edges@[(i,j)].target.0 as int] implies absent[i as int] by {
            if f.contains_key(i) {
                let u=f[i]@[0].0;
                let p=ps[u as int];
                let k=p.calls@[j as int] as int;
                assert(w[u as int].actor==InstanceId(i));
                assert(p.calls@.len()==d.summary(i as int).calls@.len());
                assert(w[k].key(self.index@,d)==d.request(self.index@,InstanceId(i),j,p.registers@));
                assert(w[k].actor==d.frames.edges@[(i,j)].target);
                assert(f.contains_key(w[k].actor.0));
            }
        }
        assert(d.frames.free(d.code@,roots,n as int,0,absent));
        assert forall |i:u32| i<n && d.frames.active@[i as int] implies #[trigger] f.contains_key(i) by {
            assert(!absent[i as int]);
        }
    }

    proof fn realize<I:Interner>(self,d:&Dispatch,w:Contexts,ps:Shapes,b:Bodies,roots:usize)
        requires d.ready(),d.resolved(),self.certified(d),w.valid(),derived(self.index@,d,w.nodes@),crate::contexts::starts(w.nodes@,roots),
            self.staged::<I>(d,w.nodes@,ps),ps.len()==w.nodes@.len(),b.groups==w.groups,b.represents(ps),
            forall |i:u32| i<d.frames.items@.len() && d.frames.active@[i as int] ==> #[trigger] w.groups@.contains_key(i)
        ensures (Emission{frames:&b,code:d.code,types:d.types}).ready(),self.handoff::<I>(d,b,roots)
    {
        let e=Emission{frames:&b,code:d.code,types:d.types};
        assert forall |l:int| live(b.plans@,l) implies {
            let v=#[trigger] b.plans@[l];
            let j=v.owner.0 as int;
            &&& v.aligned(&e) && b.positions@[j]==l && v.safe(b.positions@.len())
            &&& v.template.index()<d.code@.len() && v.calls@.len()==d.code@[v.template.index() as int].calls@.len() && d.code@[v.template.index() as int].defined()
        } by {
            let j=b.plans@[l].owner.0 as int;
            let u=w.nodes@[j].actor.0 as int;
            assert(ps[j]==b.plans@[l]);
            assert(w.nodes@[j].basis(d));
            assert(d.frames.items@[u].index()<d.code@.len());
            assert(d.code@[ps[j].template.index() as int]==d.summary(u));
            assert(ps[j].aligned(&e));
        }
        assert forall |id:InstanceId| id.0<b.positions@.len() implies #[trigger] b.has(id) by {
            assert(b.chosen(id).template==ps[id.0 as int].template);
        }
        assert(e.ready());
        assert forall |u:u32,j:usize| u<ps.len() && j<ps[u as int].calls@.len() implies
            #[trigger] self.crosses(d,ps,w.nodes@,b,u,j) by {
            let i=u as int;
            let x=w.nodes@[i].actor;
            let v=InstanceId(ps[i].calls@[j as int] as u32);
            let k=v.0 as int;
            let h=w.nodes@[k];
            let p=ps[i];
            let start=b.chosen(InstanceId(u));
            let end=b.chosen(v);
            let a=ps;
            assert(ps[i].layout()==start.layout());
            assert(a[i].safe(a.len()));
            assert(p.template==d.frames.items@[x.0 as int]);
            assert(a[i].calls@[j as int]==k);
            assert(h.key(self.index@,d)==d.request(self.index@,x,j,p.registers@));
            assert(self.observed().meets(d,h,ps[k]));
            assert(d.assigned(x.0,j));
            assert(h.actor==d.frames.edges@[(x.0,j)].target);
            assert(ps[k].template==d.frames.items@[h.actor.0 as int]);
            assert(ps[k].layout()==end.layout());
            let c=d.at(x.0 as int,j as int);
            let r=c.site.result as int;
            assert(p.layout().1[r]==p.registers@[r].site.storage);
            assert(start.layout().1[r]==start.registers@[r].site.storage);
            assert(p.layout().1.len()==p.registers@.len() && start.layout().1.len()==start.registers@.len());
            assert(r<start.registers@.len());
            assert(ps[k].layout().1.len()==ps[k].registers@.len() && end.layout().1.len()==end.registers@.len());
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
        assert(self.handoff::<I>(d,b,roots));
    }
}
}
