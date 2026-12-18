use vstd::{std_specs::btree::*,laws_cmp::{obeys_cmp,obeys_cmp_concrete_eq}};
verus! {
broadcast use {
    vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq,
    vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq,
};

spec fn usable<K:Ord,V>(m:&BTreeMap<K,V>)->bool {
    obeys_cmp::<K>() && obeys_cmp_concrete_eq::<K>() && btree_map_inv(m)
}

spec fn at_site<K,V>(m:Map<(Option<ExprIdx>,K),V>,p:Option<ExprIdx>,k:K)->Option<V>{
    if m.contains_key((p,k)) {Some(m[(p,k)])}
    else if m.contains_key((None,k)) {Some(m[(None,k)])}else{None}
}

impl GeneratedCalls {
    pub(crate) closed spec fn protocol(self,caller:InstanceId,site:Option<ExprIdx>)->Option<IteratorTargets> {
        at_site(self.iterations@,site,caller)
    }
    pub(crate) closed spec fn ready(self)->bool {
        &&& usable(&self.shared) && usable(&self.iterations)
        &&& forall|i:int|0<=i<self.by_body@.len() ==> usable(&#[trigger] self.by_body@[i])
    }
    pub(crate) closed spec fn accepts(self,id:Option<InstanceId>)->bool {
        if let Some(i)=id {i.0<self.by_body@.len()}else{true}
    }
    pub(crate) closed spec fn selected(self,caller:Option<InstanceId>,site:Option<ExprIdx>,f:Runtime)->Option<InstanceId> {
        if self.shared@.contains_key(f){Some(self.shared@[f])}
        else if let Some(i)=caller {at_site(self.by_body@[i.0 as int]@,site,f)}
        else{None}
    }
}

#[verifier::ext_equal]
pub(super) enum Event {
    Link(Option<InstanceId>,Runtime,InstanceId),
    Observe(InstanceId,InstanceId,Ty),
    Raise(Ty),
    Probe(InstanceId,Provenance,Probe,Option<CallProbe>),
    Reentry(InstanceId,Provenance),
    Import(InstanceId,Option<ExprIdx>,Runtime,InstanceId,Seq<Value>,Provenance),
    Other,
}

pub(super) struct Log {
    pub(super) active:Option<(InstanceId,Option<Point>)>,
    pub(super) events:Seq<Event>,
}

impl Log {
    pub(super) closed spec fn point(self,c:InstanceId)->Option<ExprIdx> {
        match self.active {Some((owner,Some(Point::Expression(i)))) if owner==c=>Some(i),_=>None}
    }

    pub(super) closed spec fn record(self,e:Event)->Self { Log{events:self.events.push(e),..self} }
}

pub(super) trait PlanModel:Sized {
    spec fn routes(&self)->GeneratedCalls;
    spec fn log(&self)->Log;
}

pub(super) closed spec fn prepared<P:PlanModel>(p:&P,c:InstanceId)->bool {
    p.routes().ready() && p.routes().accepts(Some(c))
}

impl GeneratedCalls {
    pub(super) closed spec fn extends(self,prior:Self)->bool {
        &&& self.ready() && prior.by_body@.is_prefix_of(self.by_body@)
        &&& self.shared==prior.shared && self.iterations==prior.iterations
    }
}

pub(super) closed spec fn linked<P:PlanModel,E>(a:&P,b:&P,c:Option<InstanceId>,f:Runtime,out:Result<InstanceId,E>)->bool {
    if let Ok(t)=out { b.routes().extends(a.routes()) && b.log()==a.log().record(Event::Link(c,f,t)) } else {true}
}

spec fn imports(c:InstanceId,f:Runtime,t:InstanceId,r:Ty)->Seq<Event>{
    seq![Event::Link(Some(c),f,t),Event::Observe(c,t,r),Event::Raise(r)]
}

spec fn raised(events:Seq<Event>,n:int)->Ty {
    match events[n+2]{Event::Raise(t)=>t,_=>arbitrary()}
}

pub(super) closed spec fn resolved<P:PlanModel,E>(a:&P,b:&P,c:InstanceId,f:Runtime,out:Result<InstanceId,E>)->bool {
    if let Ok(t)=out {
        &&& b.routes().extends(a.routes()) && b.log().active==a.log().active
        &&& b.log().events==a.log().events+imports(c,f,t,raised(b.log().events,a.log().events.len() as int))
    }else{true}
}

pub(super) closed spec fn registered<P:PlanModel,E>(a:&P,b:&P,c:InstanceId,f:Runtime,out:Result<(Option<ExprIdx>,InstanceId),E>)->bool {
    if let Ok((site,t))=out {
        let i=c.0 as int;
        let x=a.routes();
        let z=b.routes();
        &&& prepared(b,c) && site==a.log().point(c)
        &&& b.log().active==a.log().active && (b.log().events==a.log().events+imports(c,f,t,raised(b.log().events,a.log().events.len() as int)))
        &&& z.shared==x.shared && z.iterations==x.iterations
        &&& z.by_body@[i]@==x.by_body@[i]@.insert((site,f),t)
        &&& forall|j:int|0<=j<x.by_body@.len() && i!=j ==> #[trigger] z.by_body@[j]==x.by_body@[j]
    }else{true}
}

pub(super) closed spec fn planned<P:PlanModel,E>(a:&P,b:&P,c:InstanceId,out:Result<(),E>)->bool {
    if out.is_ok() {
        let x=a.routes();
        let z=b.routes();
        let site=a.log().point(c);
        let t=z.protocol(c,site).unwrap();
        &&& prepared(b,c) && b.log().active==a.log().active
        &&& z.protocol(c,site).is_some() && z.iterations@==x.iterations@.insert((site,c),t)
        &&& x.by_body@.is_prefix_of(z.by_body@) && x.shared==z.shared
        &&& {
            let at=a.log().events.len() as int;
            let events=b.log().events;
            events==a.log().events
                + imports(c,Runtime::OpenIterator,t.open,raised(events,at))
                + imports(c,Runtime::StepIterator,t.step,raised(events,at+3))
                + imports(c,Runtime::IteratorValue,t.value,raised(events,at+6))
                + imports(c,Runtime::CloseIterator,t.close,raised(events,at+9))
        }
    }else{true}
}

#[verifier::spinoff_prover]
proof fn registry_keys()
    ensures obeys_cmp::<Runtime>(),obeys_cmp_concrete_eq::<Runtime>(),
        obeys_cmp::<(Option<ExprIdx>,Runtime)>(),obeys_cmp_concrete_eq::<(Option<ExprIdx>,Runtime)>(),
        obeys_cmp::<(Option<ExprIdx>,InstanceId)>(),obeys_cmp_concrete_eq::<(Option<ExprIdx>,InstanceId)>(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
}

pub(super) closed spec fn imported<H:Copy>(a:Actuals<H>,role:Role,target:InstanceId,out:Provenance)->Event {
    match a.site.operation {
        Operation::Generated(p,f) if role==Role::Call(0) && a.site.context.is_none()
            && a.receiver==Provenance::EMPTY && a.function==Provenance::EMPTY
            && a.reject.is_none() && a.spread.is_none()
            =>Event::Import(a.site.owner,p,f,target,a.args@,out),
        _=>Event::Other,
    }
}

spec fn state(p:Provenance)->Value {
    Value{ty:Ty::DYNAMIC,origin:p}
}

spec fn scalar(ty:Ty)->Value {
    Value{ty,origin:Provenance::EMPTY}
}

spec fn result(e:Event)->Provenance {
    match e { Event::Import(_,_,_,_,_,r)=>r,_=>arbitrary() }
}

pub(super) closed spec fn planned_iteration<P:PlanModel>(a:&P,b:&P,c:InstanceId,src:Provenance,out:Provenance)->bool {
    use Event::Import;
    let p=a.log().point(c);
    let s=a.log().events;
    let e=b.log().events;
    let n=s.len() as int;
    if let Some(t)=a.routes().protocol(c,p) {
        let q=Event::Probe(c,src,Probe::Iterator,Some(CallProbe::Known));
        let opened=result(e[n+1]);
        let receiver=state(opened);
        ||| (e==s.push(Event::Probe(c,src,Probe::Iterator,None)) && out==Provenance::EMPTY)
        ||| (e==s.push(Event::Probe(c,src,Probe::Iterator,Some(CallProbe::Opaque))).push(Event::Reentry(c,src)) && out==Provenance::UNKNOWN)
        ||| e=~~=s.push(q)
            .push(Import(c,p,Runtime::OpenIterator,t.open,seq![state(src),scalar(Ty::BOOLEAN)],opened))
            .push(Import(c,p,Runtime::StepIterator,t.step,seq![receiver,scalar(Ty::NUMBER)],result(e[n+2])))
            .push(Import(c,p,Runtime::IteratorValue,t.value,seq![receiver],out))
            .push(Import(c,p,Runtime::CloseIterator,t.close,seq![receiver,scalar(Ty::BOOLEAN)],result(e[n+4])))
    } else {e==s && out==Provenance::EMPTY}
}
}
