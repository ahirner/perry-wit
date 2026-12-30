use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::site::Route;
use crate::root::RegisterPlan;
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {crate::index::distinct,crate::index::unrelated,crate::law::charge,crate::law::after,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
use crate::index::chooses;
use crate::contexts::{Context,derived};
use crate::index::{partners,deliveries};
spec fn work(t:&TypeTable,s:History,success:bool)->nat {
    crate::law::total(crate::law::arrivals(s),|a:(History,Fact)|
        if success {deliveries(a.0,a.1,t)} else {partners(a.0,a.1,t).len()})
}
pub(super) open spec fn listeners(m:Map<Bucket,Vec<Reader>>)->ISet<(Node,Reader)> {
    ISet::new(|x:(Node,Reader)|m.contains_key(x.0.bucket()) && m[x.0.bucket()]@.contains(x.1))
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
    pub closed spec fn initial(self)->bool {
        self.history()==Seq::empty() && (forall |t:&TypeTable| #[trigger] self.start(t))
            && self.ready@ =~= ISet::empty() && self.watchers() =~= ISet::empty()
    }
    pub(super) proof fn begin(self,t:&TypeTable) requires self.initial()
        ensures self.history()==Seq::empty(),self.start(t),self.ready@==ISet::empty(),self.watchers()==ISet::empty() {}
    pub(super) open spec fn listens(self,i:Node,r:Reader)->bool {
        self.watchers().contains((i,r))
    }
    pub(super) open spec fn alerts(self,z:Self)->bool {
        forall |i:Node,r:Reader| #[trigger] self.listens(i,r) ==>
            z.listens(i,r) && (z.pending().contains(r) || crate::index::history(self.history(),i)==crate::index::history(z.history(),i))
    }
    pub(super) open spec fn causes(self,z:Self,r:Reader,f:Fact)->bool {
        !self.facts().contains(f) && z.facts().contains(f) &&
            (crate::index::owner(f) matches Some(n) && self.watchers().contains((n,r)))
    }
    pub(super) open spec fn informs(self,z:Self)->bool {
        self.alerts(z) && self.readers==z.readers && self.ready@<=z.ready@
            && self.history().is_prefix_of(z.history())
            && (self.history()==z.history() ==> self.ready==z.ready)
            && (forall |r:Reader| #[trigger] z.ready@.contains(r) ==> self.ready@.contains(r)
                || (exists |f:Fact| #[trigger] self.causes(z,r,f)))
    }
    pub(super) open spec fn start(self,t:&TypeTable)->bool { self.valid(t) && closed(t,self.facts()) }
    pub(super) closed spec fn saturated(self,z:Self,q:Agenda,t:&TypeTable)->bool {
        z.valid(t) && self.informs(z) && self.cost(z,q.size(),0,t) && incremental(t,self.facts(),q@,z.facts())
            && crate::index::once(z.index@,t,self.index@.len() as int)
    }
    pub(super) open spec fn scheduled(self,z:Self,out:Option<Reader>)->bool {
        self.index==z.index && self.readers==z.readers && z.ready.sound() && self.ready.fifo(z.ready,out)
    }

}
spec fn request(p:Seq<Ty>,i:int,x:Ty)->Need {
    if i<p.len() {Need::Wit(p[i])} else if x==Ty::OPEN {Need::Store} else {Need::Guest(x)}
}
spec fn inputs(c:Option<crate::root::Contract>,t:&TypeTable)->Seq<Ty> {
    match c {Some(w)=>t.members(w.params),None=>seq![]}
}
spec fn requirement(x:Option<crate::root::Contract>)->Need {match x {Some(w)=>Need::Wit(w.result),None=>Need::Store}}
impl Dispatch<'_> {
    spec fn fits(self,key:crate::contexts::Key,layout:crate::instances::Ports)->bool {
        let c=self.summary(key.0 as int);
        let n=c.arity as int;
        &&& key.1.len()==n+1 && n<=layout.1.len()
        &&& !c.asynchronous ==> (key.1[n] matches Some(h) ==> layout.0==h)
        &&& forall |k:int| #![trigger key.1[k]] #![trigger layout.1[k]] 0<=k<n ==> (key.1[k] matches Some(h) ==> layout.1[k]==h)
    }
}
struct Observations(History);
impl Transfer {
    spec fn observed(self)->Observations { Observations(self.index@) }
}
impl Observations {
    spec fn arranges<I:Interner>(self,d:&Dispatch,w:Seq<Context>,i:int,v:FramePlan)->bool {
        let x=w[i];
        let k=x.actor.0 as int;
        &&& v.owner.0==i && v.template==d.frames.items@[k]
        &&& self.delivered::<I>(d,x,v) && d.fits(x.key(self.0,d),v.layout())
        &&& self.routes(d,w,x.actor,v.registers@,v.calls@) && v.calls@.len()==d.summary(k).calls@.len()
    }

    spec fn receiver(self,d:&Dispatch,o:Context,n:int)->Option<crate::engine::relation::OriginId> {
        match crate::index::evidence(crate::index::published(self.0,o.at(self.0,d,0))) {
            Evidence::One(Value {origin:Provenance::Object(id),..}) if n>0=>Some(id),
            _=>None,
        }
    }
    spec fn unique_heap(self,t:&TypeTable,x:Slot)->bool {
        crate::index::evidence(crate::index::published(self.0,x)) matches Evidence::One(v)
            && v.origin is Object && {
                let k=t.form(v.ty);
                k is Fixed || k is RecordLiteral || k is ListLiteral || k is PromiseView
            }
    }
    spec fn unique(self,i:Slot,y:Ty)->bool { crate::index::evidence(crate::index::published(self.0,i)) matches Evidence::One(x) && x.ty==y }
    spec fn planned<I:Interner>(self,d:&Dispatch,o:Context,p:Seq<Ty>,s:Seq<Ty>,t:&TypeTable,v:Seq<RegisterPlan>)->bool {
        s.len()==v.len() && forall |i:int| 0<=i<s.len() ==> {
            let candidate= #[trigger] v[i];
            let n=request(p,i,s[i]);
            let at=o.at(self.0,d,i as u32);
            (i<p.len() ==> candidate.site.access==crate::site::Access::Validate(p[i])) &&
            candidate.addressing.valid() && chooses::<I>(self.0,at,t,n,candidate,candidate.kept)
        }
    }
    spec fn routes(self,d:&Dispatch,w:Seq<Context>,x:InstanceId,v:Seq<RegisterPlan>,xs:Seq<usize>)->bool {
        forall |j:int| 0<=j<xs.len() ==> {
            let u=#[trigger] xs[j] as int;
            u<w.len() && w[u].key(self.0,d)==d.request(self.0,x,j as usize,crate::instances::handles(v))
        }
    }
    spec fn result_at<I:Interner>(self,d:&Dispatch,x:Context,out:FramePlan,v:RegisterPlan)->bool {
        let i=x.actor.0 as int;
        let dst=(out.owner.env())(Place::Result);
        let c=d.summary(i).contract;
        let t=d.types;
        let at=x.output(self.0,d);
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let n=requirement(c);
            &&& chooses::<I>(self.0,at,t,n,v,v.kept)
            &&& out.result==v.site.command(dst,true)
            &&& out.result.value==dst
            &&& match c {
            None=>out.boundary is None,
            Some(w)=>out.boundary matches Some((p,mode)) && {
                &&& t.members(w.params).len()<=out.registers@.len() && p.declared::<I>(t,t.members(w.params),w.result) && out.result.route==Route::Validate(w.result)
                &&& (mode is Identity)==(v.kept && self.unique(at,w.result) && (t.form(w.result) matches TyKind::Fixed(Aggregate::Array(y)) ==>
                    self.unique(el,y) && (crate::index::evidence(crate::index::published(self.0,at)) matches Evidence::One(x) && x.origin is Object)))
            },
        }
    }
    spec fn delivered<I:Interner>(self,d:&Dispatch,x:Context,out:FramePlan)->bool {
        let i=x.actor.0 as int;
        let c=d.summary(i).contract;
        let t=d.types;
        &&& out.receiver==self.receiver(d,x,out.registers@.len() as int)
        &&& out.captures@.len()==d.summary(i).bindings@.len()
        &&& forall |j:int| 0<=j<out.captures@.len() ==> d.summary(i).bindings@[j].selects(self.0,t,x.actor,#[trigger] out.captures@[j])
        &&& self.planned::<I>(d,x,inputs(c,t),d.summary(i).requests@,t,out.registers@)
        &&& exists |v:RegisterPlan| #[trigger] self.result_at::<I>(d,x,out,v)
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
            j<v.len() && v[j].owner.0==c[i] && p[c[i] as int]==j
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
            &&& p.observation(self.positions@)==a[i].observation(self.positions@)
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
            &&& p.observation(v.positions@)==a[i].observation(v.positions@)
        } by {
            let i=id.0 as int;
            assert(v.positions@[i]<v.plans@.len());
            assert(r(i,i));
            let x=a[i];
            let y=v.chosen(id);
            assert(self.key(c,i)==self.key(c,c[i] as int));
            assert(y.observation(v.positions@) =~= x.observation(v.positions@)) by {
                assert forall |j:int| live(x.calls@,j) implies
                    v.positions@[#[trigger] x.calls@[j] as int]==v.positions@[y.calls@[j] as int] by {
                    assert(x.observation(c)[j]==y.observation(c)[j]);
                }
            }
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
        match c.callee { crate::body::Callee::Direct(k)=>Some(k), other=>self.at(i.at(c.arguments@[0])).callable(t,other) }
    }
    pub(super) open spec fn linked(self,d:&Dispatch,i:u32,j:usize)->bool{
        d.assigned(i,j) && self.target(d.types,InstanceId(i),d.summary(i as int).calls@[j as int])==Some(d.at(i as int,j as int).template)
    }
    spec fn staged<I:Interner>(self,d:&Dispatch,w:Seq<Context>,ps:Shapes)->bool {
        ps.len()<=w.len() && forall |i:int| live(ps,i) ==> self.observed().arranges::<I>(d,w,i,#[trigger] ps[i])
    }
    spec fn crosses(self,d:&Dispatch,ps:Shapes,w:Seq<Context>,b:Bodies,i:u32,j:usize)->bool {
        let from=InstanceId(i);
        let to=InstanceId(ps[i as int].calls@[j as int] as u32);
        let caller=w[i as int].actor;
        let callee=w[to.0 as int].actor;
        let c=d.at(caller.0 as int,j as int);
        let start=b.chosen(from);
        let actual=InstanceId(start.calls@[j as int] as u32);
        let end=b.chosen(actual);
        let args=start.layout().1;
        let (result,params)=end.layout();
        let unique=|s:Slot|self.observed().unique_heap(d.types,s);
        let r=c.site.result;
        let key=d.request(self.index@,caller,j,args);
        &&& self.linked(d,caller.0,j) && d.frames.edges@[(caller.0,j)].target==callee
        &&& b.has(from) && b.has(to) && end.template==c.template
        &&& j<start.calls@.len() && b.has(actual) && end==b.chosen(to)
        &&& start.registers@.len()==d.summary(caller.0 as int).requests@.len()
        &&& key==w[to.0 as int].key(self.index@,d) && d.fits(key,end.layout())
        &&& !c.body.asynchronous && unique((callee.env())(Place::Result)) && unique(caller.at(r)) ==>
            r<args.len() && args[r as int]==result
        &&& forall |k:int| 0<=k<c.operands().len() && k<c.body.arity ==> {
            let a=#[trigger] c.operands()[k];
            unique(caller.at(a)) && unique(callee.at(k as u32)) ==> a<args.len() && k<params.len() && args[a as int]==params[k]
        }
    }

    pub(super) closed spec fn handoff<I:Interner>(self,d:&Dispatch,b:Bodies,roots:usize)->bool {
        exists |w:Seq<Context>,ps:Shapes| {
            &&& crate::contexts::starts(w,roots) && crate::contexts::located(w,b.groups@)
            &&& ps.len()==w.len() && #[trigger] self.staged::<I>(d,w,ps)
            &&& b.represents(ps) && derived::<I>(self.index@,d,w)
            &&& forall |i:u32| i<d.frames.items@.len() && d.frames.active@[i as int] ==> #[trigger] b.groups@.contains_key(i)
            &&& forall |u:u32,j:usize| u<ps.len() && j<ps[u as int].calls@.len() ==> #[trigger] self.crosses(d,ps,w,b,u,j)
        }
    }
    proof fn realize<I:Interner>(self,d:&Dispatch,w:Contexts,ps:Shapes,b:Bodies,roots:usize)
        requires d.ready(),d.resolved(),self.certified(d),w.valid(),derived::<I>(self.index@,d,w.nodes@),crate::contexts::starts(w.nodes@,roots),
            self.staged::<I>(d,w.nodes@,ps),ps.len()==w.nodes@.len(),b.groups==w.groups,b.represents(ps),
            d.frames.graph(d.code@).reachable(roots,d.frames.active@)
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
            assert(ps[i].calls@[j as int]==k);
            let start=b.chosen(InstanceId(u));
            assert(ps[i].layout()==start.layout());
            assert(ps[i].observation(b.positions@)[j as int]==start.observation(b.positions@)[j as int]);
            assert(w.nodes@[k].key(self.index@,d)==d.request(self.index@,x,j,ps[i].layout().1));
            assert(d.assigned(x.0,j));
            assert(ps[k].layout()==b.chosen(v).layout());
            let key=d.request(self.index@,x,j,start.layout().1);
            let actual=InstanceId(start.calls@[j as int] as u32);
            assert(b.chosen(actual)==b.chosen(v));
            assert(d.fits(key,b.chosen(actual).layout()));
        }
        reveal(crate::contexts::located);
        let g=d.frames.graph(d.code@);
        let has=|i:u32| b.groups@.contains_key(i);
        assert forall |i:u32| i<roots implies #[trigger] has(i) by {
            assert(w.nodes@[i as int].actor.0==i);
        }
        assert forall |s:(u32,usize)| g.site(s) && has(s.0) &&
            #[trigger] g.edges.contains_key(s) implies has(g.edges[s].target.0) by {
            let i=b.groups@[s.0]@[0].0;
            assert(w.nodes@[i as int].actor.0==s.0);
            assert(self.crosses(d,ps,w.nodes@,b,i,s.1));
        }
        assert(g.covers(roots,has));
        assert forall |i:u32| i<g.items.len() && d.frames.active@[i as int] implies #[trigger] b.groups@.contains_key(i) by {
            assert(g.necessary(roots,i));
            assert(has(i));
        }
        assert(self.handoff::<I>(d,b,roots));
    }
}
}
