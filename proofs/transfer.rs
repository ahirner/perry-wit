use vstd::std_specs::hash::hash_map_inv;
verus! {
use crate::site::{Action,Operation,Route,Wire,Crossing};
use crate::root::RegisterPlan;
use crate::fact::{Facts,advance,closed,frontier,incremental,facts};
broadcast use {crate::index::distinct,crate::index::unrelated,crate::law::charge,crate::law::after,vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_filter_push,Seq::<_>::lemma_filter_len_push,Seq::<_>::lemma_take_succ_push, Seq::<_>::lemma_take_len};
type History=Seq<Fact>;
use crate::index::chooses;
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
impl Transfer {
    spec fn receiver(self,d:&Dispatch,o:InstanceId,n:int)->Option<crate::engine::relation::OriginId> {
        match crate::index::evidence(crate::index::published(self.index@,d.home(o.at(0)))) {
            Evidence::One(Value {origin:Provenance::Object(id),..}) if n>0=>Some(id),
            _=>None,
        }
    }
    spec fn unique(self,i:Slot,y:Ty)->bool { crate::index::evidence(crate::index::published(self.index@,i)) matches Evidence::One(x) && x.ty==y }
    spec fn planned<I:Interner>(self,d:&Dispatch,o:InstanceId,p:Seq<Ty>,s:Seq<Ty>,t:&TypeTable,v:Seq<RegisterPlan>)->bool {
        s.len()==v.len() && forall |i:int| 0<=i<s.len() ==> {
            let candidate= #[trigger] v[i];
            let n=request(p,i,s[i]);
            let at=d.home(o.at(i as u32));
            (exists |k:bool| #[trigger] chooses::<I>(self.index@,at,t,n,candidate,k))
        }
    }
    spec fn unique_heap(self,t:&TypeTable,x:Slot)->bool {
        self.at(x) matches Evidence::One(v) && v.origin is Object &&
            (t.form(v.ty) is RecordLiteral || t.form(v.ty) is ListLiteral)
    }
    pub(super) closed spec fn congruent(self,d:&Dispatch,b:Bodies)->bool {
        forall |i:u32,j:usize| #[trigger] d.frames.valid_site(d.code@,i as int,j as int) ==> {
            let from=InstanceId(i);
            let to=d.frames.targets@[(i,j)];
            let c=d.at(i as int,j as int);
            let r=c.site.result;
            let source=(to.env())(crate::relation::Place::Result);
            let target=from.at(r);
            !c.body.asynchronous && self.unique_heap(d.types,source) && self.unique_heap(d.types,target) ==>
                b.has(from) && b.has(to) && r<b.chosen(from).registers@.len() &&
                b.chosen(to).result.storage==b.chosen(from).registers@[r as int].site.storage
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
    spec fn delivered<I:Interner>(self,i:int,d:&Dispatch,out:FramePlan)->bool {
        let c=d.summary(i).contract;
        let t=d.types;
        let at=Slot((i as u32,(u32::MAX-2) as u32));
        let el=Slot((i as u32,(u32::MAX-5) as u32));
        let n=requirement(c);
        &&& forall |j:usize| j<d.summary(i).calls@.len() ==> #[trigger] self.linked(d,i as u32,j)
        &&& out.validates(c,t)
        &&& out.receiver==self.receiver(d,out.owner,out.registers@.len() as int)
        &&& out.captures@.len()==d.summary(i).bindings@.len()
        &&& forall |j:int| 0<=j<out.captures@.len() ==> d.summary(i).bindings@[j].selects(self.index@,t,out.owner,#[trigger] out.captures@[j])
        &&& out.aligned(d) && out.owner==InstanceId(i as u32) && self.planned::<I>(d,out.owner,inputs(c,t),d.summary(i).requests@,t,out.registers@) && (exists |k:bool,v:RegisterPlan| {
            &&& #[trigger] chooses::<I>(self.index@,at,t,n,v,k)
            &&& out.result==v.site.command(at,Action::Cast,true)
            &&& out.result.operation==Operation::Alias(at)
            &&& match c {
            None=>out.boundary is None,
            Some(w)=>out.boundary matches Some((p,mode)) && {
                &&& t.members(w.params).len()<=out.registers@.len() && p.declared::<I>(t,t.members(w.params),w.result) && out.result.route==Route::Validate(w.result)
                &&& (mode is Identity)==(k && self.unique(at,w.result) && (t.form(w.result) matches TyKind::Fixed(Aggregate::Array(y)) ==>
                    self.unique(el,y) && (crate::index::evidence(crate::index::published(self.index@,at)) matches Evidence::One(x) && x.origin is Object)))
            },
        }})
    }
    spec fn selects<I:Interner>(self,d:&Dispatch,a:Shapes,ps:Draft)->bool {
        &&& ps.len()==a.len()
        &&& forall |i:int| #![trigger ps[i]] #![trigger a[i]] 0<=i<a.len() ==> {
            let plan=ps[i];
            let l=a[i];
            &&& l.is_some()==d.frames.active@[i] && plan.is_some()==l.is_some()
            &&& l matches Some(x) ==> self.delivered::<I>(i,d,plan.unwrap())
                && d.layout(i,x,plan.unwrap())
        }
    }
    pub(super) closed spec fn handoff<I:Interner>(self,z:Self,d:&Dispatch,v:Bodies)->bool {
        &&& self.index@==z.index@ && z.valid(d.types) && z.ready==self.ready && z.readers==self.readers
        &&& forall |i:int| 0<=i<v.plans@.len() ==> {
            let p=#[trigger] v.plans@[i];
            self.delivered::<I>(p.owner.0 as int,d,p)
        }
    }
}

use crate::instances::{live,Viewpoint};
type Shapes=Seq<Option<Layout>>;
type Draft=Seq<Option<FramePlan>>;
impl Dispatch<'_> {
    spec fn home(self,i:Slot)->Slot {
        if self.frames.homes@.contains_key(i.0) {self.frames.homes@[i.0]} else {i}
    }
    spec fn ports(self,i:int,p:FramePlan)->Seq<crate::TypeHandle> {
        let b=self.summary(i);
        (b.parameters@.map_values(|r:u32|p.registers@[r as int].site.storage)
        + b.links@.map_values(|l:crate::body::Link|p.registers@[l.local as int].site.storage)).push(p.result.storage)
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
    proof fn graph<I:Interner>(self,d:&Dispatch,a:Shapes,ps:Draft)
        requires d.ready(),d.resolved(),self.selects::<I>(d,a,ps),a.len()==d.frames.items@.len()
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
    proof fn project<I:Interner>(self,d:&Dispatch,a:Shapes,ps:Draft,c:Seq<usize>,v:Bodies)
        requires d.ready(),self.selects::<I>(d,a,ps),d.frames.graph(a),d.frames.quotient(a,c),
            v.positions@.len()==a.len(),d.picks(a,ps,c,v.positions@,v.plans@)
        ensures d.planned(v),d.compact(v),
            forall |k:int| 0<=k<v.plans@.len() ==> self.delivered::<I>(v.plans@[k].owner.0 as int,d,#[trigger] v.plans@[k])
    {
        let f=*d.frames;
        assert forall |k:int| 0<=k<v.plans@.len() implies self.delivered::<I>(v.plans@[k].owner.0 as int,d,#[trigger] v.plans@[k]) by {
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
