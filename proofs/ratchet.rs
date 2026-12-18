use vstd::std_specs::hash::{builds_valid_hashers,obeys_key_model,hash_set_inv};
use crate::coverage::{costed,inserted};
verus! {
#[cfg(ignore_space)]
pub open spec fn space() -> bool { false }
#[cfg(not(ignore_space))]
pub open spec fn space() -> bool { true }

}

verus! {
broadcast use {crate::coverage::prefixes,Scan::start,Scan::step};
trait Owned:Sized {spec fn cells(&self)->nat;}
impl Owned for Inventory {spec fn cells(&self)->nat {1}}
impl<S:Keys> Owned for Descriptors<S> {spec fn cells(&self)->nat {self.occupied()}}
impl<H> Owned for HashSet<InventoryId,H> {spec fn cells(&self)->nat {self@.len()}}
impl Owned for Vec<Key> {spec fn cells(&self)->nat {self@.len()}}

pub(super) closed spec fn hashes<S:Keys>()->bool {
    builds_valid_hashers::<S::Hasher>() && obeys_key_model::<InventoryId>() &&
        vstd::laws_eq::obeys_concrete_eq::<InventoryId>()
}

pub(super) struct Snapshot {
    pub(super) local:Seq<Key>,
    pub(super) visible:Seq<Key>,
    pub(super) consumers:Set<InventoryId>,
    pub(super) overhead:nat,
    pub(super) owned:nat,
    pub(super) backed:bool,
    pub(super) offers:nat,
    pub(super) inspections:nat,
}

impl<S:Keys> Row<S> {
    pub(super) closed spec fn initial(self,a:Address,keys:Descriptors<S>)->bool {
        let v=self.view();
        &&& v.valid() && self.kind==a.1 && v.local==keys.local.entries()
        &&& v.d()==0 && v.inspections==0 && v.visible==keys.visible()
        &&& v.offers==keys.attempts.probes() && v.overhead==keys.overhead()
    }

    pub(super) closed spec fn view(self)->Snapshot {
        Snapshot {
            local:self.keys.local.entries(),
            visible:self.keys.visible(), consumers:self.consumers@,
            overhead:self.keys.overhead(),owned:self.occupied(),
            backed:hashes::<S>() && hash_set_inv(&self.consumers) && self.keys.valid(),
            offers:self.keys.attempts.probes()+self.requests.probes(), inspections:self.requests.probes(),
        }
    }
}

impl Snapshot {
    pub(super) closed spec fn compact(self) -> bool { self.owned == 1 + self.k() + self.d() + if self.overhead>0 {self.q()} else {0nat} }

    pub(super) closed spec fn valid(self) -> bool {
        self.backed && summarized(self.local,self.visible,self.overhead) && (space() ==> self.compact())
    }
    spec fn k(self) -> nat { self.local.len() }
    spec fn q(self) -> nat { self.visible.len() }
    pub(super) closed spec fn d(self) -> nat { self.consumers.len() }
    spec fn applies(self,p:Contribution)->bool {
        self.visible.to_set().contains(p.1) && self.consumers.contains(p.0)
    }
    spec fn plan(self, input:Input) -> Option<Input> {
        match input {
            Input::Descriptor(key) => if self.visible.contains(cross(key)) {None}
                else {Some(Input::Descriptor(cross(key)))},
            Input::Inspection(target) => if self.consumers.contains(target) {None}
                else {Some(input)},
        }
    }
    pub(super) closed spec fn includes(self, input: Input) -> bool {
        match input {
            Input::Descriptor(key) => self.local.contains(key),
            Input::Inspection(target) => self.consumers.contains(target),
        }
    }
    spec fn extends(self, prev: Snapshot, input: Input) -> bool {
        let fresh = !prev.includes(input);
        &&& self.inspections==prev.inspections+(input is Inspection) as nat
        &&& self.local == match input {
            Input::Descriptor(key) => add(prev.local,key),
            _ => prev.local,
        }
        &&& self.visible == match input {
            Input::Descriptor(key) => add(prev.visible,cross(key)),
            _ => prev.visible,
        }
        &&& self.q() == prev.q() + if matches!(input,Input::Descriptor(_)) && prev.plan(input).is_some() {1nat} else {0nat}
        &&& self.overhead>=prev.overhead
        &&& self.consumers == match input {
            Input::Inspection(target) => prev.consumers.insert(target),
            _ => prev.consumers,
        }
        &&& self.d() == prev.d() + if matches!(input, Input::Inspection(_)) && fresh { 1nat } else { 0nat }
        &&& self.k() == prev.k() + if matches!(input, Input::Descriptor(_)) && fresh { 1nat } else { 0nat }
    }
}

impl Input {
    pub(super) closed spec fn valid(self, row: Snapshot) -> bool {
        match self {
            Input::Descriptor(key) => row.visible.contains(key),
            Input::Inspection(_) => row.includes(self),
        }
    }

    spec fn due(self,r:Snapshot)->Set<Contribution>{
        match self {
            Input::Descriptor(k)=>r.consumers.map(|t:InventoryId| (t,k)),
            Input::Inspection(t)=>r.visible.to_set().map(|k:Key| (t,k)),
        }
    }

    proof fn membership(self,r:Snapshot)
        requires self.valid(r),
        ensures forall|p:Contribution| #[trigger] self.due(r).contains(p) <==>
            r.applies(p) && (self==Input::Descriptor(p.1) || self==Input::Inspection(p.0)),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
    }
}

spec fn pairs(plan: Option<Input>, row: Snapshot) -> int {
    match plan {
        None => 0,
        Some(Input::Descriptor(_)) => row.d() as int,
        Some(Input::Inspection(_)) => row.q() as int,
    }
}

pub(super) closed spec fn scheduled(before: Snapshot, after: Snapshot, input: Input, plan: Option<Input>) -> bool {
    &&& after.extends(before, input)
    &&& if let Input::Descriptor(k)=input {
        after.local.to_set()==before.local.to_set().insert(k)
            && after.visible.to_set()==before.visible.to_set().insert(cross(k))
    }else{true}
    &&& forall|d:Input| #[trigger] d.valid(before) ==> d.valid(after)
    &&& plan == before.plan(input)
    &&& before.includes(input) ==> plan.is_none()
    &&& plan.is_some() ==> plan.unwrap().valid(after)
    &&& forall |p:Contribution| (plan.is_some() && #[trigger] plan.unwrap().due(after).contains(p))
            <==> (after.applies(p) && !before.applies(p))
    &&& after.offers == before.offers + 1
}

pub(super) closed spec fn queued(a:Snapshot,b:Snapshot,i:Input,s:InventoryId,x:Seq<Job>,y:Seq<Job>,notify:bool)->bool {
    &&& b.backed && summarized(b.local,b.visible,b.overhead)
    &&& scheduled(a,b,i,a.plan(i))
    &&& y==if let Some(delta)=a.plan(i) {x.push((s,delta))} else {x}
    &&& notify==(i is Descriptor && !a.includes(i))
}

pub(super) closed spec fn planned(result:Growth) -> Option<Input> {
    match result { Growth::Forward(delta) => Some(delta), _ => None }
}

proof fn schedule(before:Snapshot, after:Snapshot, input:Input, growth:Growth)
    requires
        before.valid(), after.extends(before,input), after.offers == before.offers+1,
        (growth is Duplicate) == before.includes(input),
        planned(growth)==before.plan(input),
    ensures scheduled(before,after,input,planned(growth)),
{
    let plan = before.plan(input);
    if let Input::Descriptor(key)=input {
        inserted(before.local,key,after.local);
        inserted(before.visible,cross(key),after.visible);
        assert(after.visible.to_set().contains(cross(key)));
    }
    assert forall|d:Input| #[trigger] d.valid(before) implies d.valid(after) by {
        if let Input::Descriptor(key)=d {
            assert(after.visible.to_set().contains(key));
        }
    }
    if let Some(b)=plan {b.membership(after);}
}
#[verifier::nonlinear]
proof fn ratchet(before: Snapshot, after: Snapshot, input: Input, plan: Option<Input>)
    requires scheduled(before, after, input, plan), after.valid(),
    ensures
        pairs(plan, after) == after.q() * after.d() - before.q() * before.d(),
        0 <= pairs(plan, after) <= after.k() + after.d(),
        after.q()+after.d()==before.q()+before.d()+if plan.is_some(){1nat}else{0nat},
{
    match input {
        Input::Descriptor(_) => (),
        Input::Inspection(_) => (),
    }
}
}
use crate::coverage::bijection;

verus! {
impl Input {
    pub(super) closed spec fn emits(self, row:Snapshot, trace:Seq<Contribution>) -> bool {
        &&& sound(row,trace)
        &&& self.due(row).subset_of(trace.to_set())
    }

    proof fn exact(self,r:Snapshot,trace:Seq<Contribution>)
        requires trace.len()==pairs(Some(self),r),r.valid(),self.valid(r),self.emits(r,trace),
        ensures trace.no_duplicates(),trace.to_set()==self.due(r),
    {
        let due=self.due(r);
        match self {
            Self::Descriptor(k)=>vstd::set_lib::lemma_map_size(r.consumers,due,|t:InventoryId| (t,k)),
            Self::Inspection(t)=>{
                r.visible.unique_seq_to_set();
                vstd::set_lib::lemma_map_size(r.visible.to_set(),due,|k:Key|(t,k));
            }
        }
        bijection(due,trace);
    }
}

spec fn sound(row:Snapshot, trace:Seq<Contribution>) -> bool {
    forall |i:int| 0<=i<trace.len() ==> row.applies(#[trigger] trace[i])
}

spec fn sends(before: Seq<Contribution>, after: Seq<Contribution>, key:Key, targets:Set<InventoryId>) -> bool {
    forall |t:InventoryId| #[trigger] delivered_keys(after,t)==
        if targets.contains(t){add(delivered_keys(before,t),key)}else{delivered_keys(before,t)}
}

proof fn sending(row:Snapshot,base:Seq<Contribution>,trace:Seq<Contribution>,key:Key,prior:Set<InventoryId>,t:InventoryId)
    requires row.visible.contains(key),row.consumers.contains(t),sound(row,trace),sends(base,trace,key,prior),
    ensures sound(row,trace.push((t,key))),sends(base,trace.push((t,key)),key,prior.insert(t)),
{
    let next=trace.push((t,key));
    assert(next.drop_last()==trace && next.last()==(t,key));
    assert forall |x:InventoryId| #[trigger] delivered_keys(next,x)==
        (if prior.insert(t).contains(x){add(delivered_keys(base,x),key)}else{delivered_keys(base,x)}) by {
        let v=delivered_keys(base,x);
        assert(v.push(key)[v.len() as int]==key);
        assert(delivered_keys(trace,x)==if prior.contains(x){add(v,key)}else{v});
    }
}

impl Batch {
    spec fn sent(self,row:Snapshot,start:Self,key:Key,targets:Set<InventoryId>,n:int)->bool {
        &&& sound(row,self.items@)
        &&& self.items@.len()==start.items@.len()+n
        &&& self.reads==start.reads
        &&& sends(start.items@,self.items@,key,targets)
    }

    spec fn inspected(self,s:Snapshot,scan:Seq<Key>,t:InventoryId,i:usize)->bool {
        &&& s.valid() && s.consumers.contains(t)
        &&& summary(scan)==s.visible
        &&& delivered_keys(self.items@,t)==summary(scan.take(i as int))
        &&& i<=scan.len()<=usize::MAX
        &&& sound(s,self.items@)
    }

    pub(super) closed spec fn measured(self,start:Scan,input:Input,row:Snapshot)->bool {
        &&& self.items@.len()==pairs(Some(input),row)
        &&& self.reads.traversed(start,if input is Inspection {row.q()+1} else {0nat})
    }

}

proof fn inspect_key(scan:Seq<Key>,s:Snapshot,i:int,t:InventoryId,b:Seq<Contribution>)
    requires s.valid(), summary(scan)==s.visible,0<=i<scan.len(),
        s.consumers.contains(t),sound(s,b),delivered_keys(b,t)==summary(scan.take(i)),
    ensures ({
        let k=cross(scan[i]);
        let next=b.push((t,k));
        &&& s.visible.contains(k)
        &&& scan==s.visible ==> k==scan[i]
        &&& sound(s,next)
        &&& delivered_keys(next,t)==summary(scan.take(i+1))
        &&& delivered_keys(next,t)==add(delivered_keys(b,t),k)
    }),
{
    let key=scan[i];
    received(seq![],scan,cross(key));
    assert(scan.to_set().contains(key));
    if scan==s.visible {received(seq![],scan,key);}
    sending(s,b,b,cross(key),Set::empty(),t);
}

spec fn destination(t:InventoryId)->spec_fn(Contribution)->Option<Key> {
    |c:Contribution| if c.0==t {Some(c.1)} else {None}
}

pub(super) closed spec fn delivered_keys(v:Seq<Contribution>,t:InventoryId)->Seq<Key> {
    accumulate(seq![],v,destination(t))
}

proof fn reported(input:Input,s:Snapshot,a:Seq<Contribution>)
    requires input.valid(s),sound(s,a),match input{
        Input::Inspection(target)=>delivered_keys(a,target)==s.visible,
        Input::Descriptor(key)=>sends(seq![],a,key,s.consumers),
    },
    ensures input.emits(s,a),
{
    input.membership(s);
    assert forall|p:Contribution| #[trigger] input.due(s).contains(p) implies a.to_set().contains(p) by {
        let (t,k)=p;
        let f=destination(t);
        if input is Descriptor {
            assert(delivered_keys(a,t)[0]==k);
        }
        accumulated(seq![],a,f);
        assert(accumulate(seq![],a,f).to_set().contains(k));
    }
}
}

// Services are paired with the admissions that produced them, even if a
// different row ran first. A late inspection freezes the exported keys.
// All consumers stay fixed while a published key is awaiting service.
verus! {
struct Service {
    row:Snapshot,
    start:Scan,
    batch:Batch,
}

struct Offer {
    input:Input,
    next:Snapshot,
    pending:Seq<Job>,
    queued:Seq<Job>,
    notify:bool,
    service:Option<Service>,
}

impl Offer {
    spec fn legal(self,source:InventoryId,a:Snapshot)->bool {
        let b=self.next;
        &&& queued(a,b,self.input,source,self.pending,self.queued,self.notify)
        &&& space() ==> b.compact()
        &&& match (a.plan(self.input),self.service) {
            (None,None)=>true,
            (Some(i),Some(s))=>{
                &&& s.row.valid() && i.valid(s.row)
                &&& if i is Inspection {s.row.visible==b.visible} else {s.row.consumers==b.consumers}
                &&& i.emits(s.row,s.batch.items@)
                &&& costed() ==> s.batch.measured(s.start,i,s.row)
            },
            _=>false,
        }
    }

    spec fn sent(self)->Seq<Contribution> {
        if let Some(s)=self.service {s.batch.items@} else {seq![]}
    }

    spec fn reads(self)->int {
        if let Some(s)=self.service {s.batch.reads.probes()-s.start.probes()} else {0}
    }

    proof fn discharge(self,source:InventoryId,a:Snapshot)
        requires costed(),a.valid(),self.legal(source,a),
        ensures ({
            let b=self.next;
            &&& b.valid() && b.offers==a.offers+1
            &&& self.queued.len()-self.pending.len()==b.q()+b.d()-a.q()-a.d()
            &&& self.sent().len()==b.q()*b.d()-a.q()*a.d()
            &&& self.sent().no_duplicates() && self.sent().len()<=b.k()+b.d()
            &&& 0<=self.reads()<=self.sent().len()+b.d()-a.d()
            &&& forall|p:Contribution| #[trigger] self.sent().contains(p) <==>
                b.applies(p) && !a.applies(p)
            &&& forall|p:Contribution| #[trigger] a.applies(p) ==> b.applies(p)
        }),
    {
        let b=self.next;
        let plan=a.plan(self.input);
        ratchet(a,b,self.input,plan);
        if let Some(i)=plan {
            let svc=self.service.unwrap();
            let n=if i is Inspection {b.q()}else{0nat};
            svc.batch.reads.exact(svc.start,n,i is Inspection);
            i.exact(svc.row,self.sent());
            assert(i.due(svc.row)==i.due(b));
        }
        assert forall|p:Contribution| #[trigger] self.sent().contains(p) <==>
                b.applies(p) && !a.applies(p) by {
            if let Some(i)=plan {assert(self.sent().to_set().contains(p)==i.due(b).contains(p));}
        }
        assert forall|p:Contribution| #[trigger] a.applies(p) implies b.applies(p) by {
            assert(Input::Inspection(p.0).valid(a));
            assert(Input::Descriptor(p.1).valid(a));
            assert(Input::Inspection(p.0).valid(b));
            assert(Input::Descriptor(p.1).valid(b));
        }
    }
}

spec fn view(initial:Snapshot,history:Seq<Offer>)->Snapshot {
    if history.len()==0 {initial} else {history.last().next}
}

spec fn run(source:InventoryId,initial:Snapshot,history:Seq<Offer>)->bool
    decreases history.len(),
{
    if history.len()==0 {initial.valid() && initial.d()==0}
    else {
        let h=history.drop_last();
        run(source,initial,h) && history.last().legal(source,view(initial,h))
    }
}

spec fn deliveries(history:Seq<Offer>)->Seq<Contribution>
    decreases history.len(),
{
    if history.len()==0 {seq![]} else {deliveries(history.drop_last())+history.last().sent()}
}

spec fn total(history:Seq<Offer>,measure:spec_fn(Offer)->int)->int
    decreases history.len(),
{
    if history.len()==0 {0} else {total(history.drop_last(),measure)+measure(history.last())}
}

proof fn history_bound(source:InventoryId,initial:Snapshot,h:Seq<Offer>)
    requires costed(),run(source,initial,h),
    ensures ({
        let b=view(initial,h);
        let sent=deliveries(h);
        &&& b.valid() && b.offers==initial.offers+h.len()
        &&& total(h,|x:Offer| x.queued.len()-x.pending.len())==b.q()+b.d()-initial.q()
        &&& total(h,|x:Offer| x.reads())<=sent.len()+b.d()
        &&& sent.len()==b.q()*b.d() && sent.no_duplicates()
        &&& forall |p:Contribution| #[trigger] sent.contains(p) <==> b.applies(p)
        &&& b.overhead<=b.k() && b.q()<=b.k()
        &&& space() ==> b.owned<=1+b.k()+b.q()+b.d()
    }),
    decreases h.len(),
{
    let b=view(initial,h);
    if h.len()==0 {
        assert(b.consumers =~= Set::empty());
        assert forall|p:Contribution| #[trigger] deliveries(h).contains(p) <==> b.applies(p) by {
            assert(!b.consumers.contains(p.0));
            assert(!deliveries(h).contains(p));
        }
        assert(b.q()*b.d()==0) by(nonlinear_arith) requires b.d()==0;
        return;
    }
    let prev=h.drop_last();
    let a=view(initial,prev);
    let x=h.last();
    history_bound(source,initial,prev);
    x.discharge(source,a);
    let older=deliveries(prev);
    let newer=x.sent();
    let all=older+newer;
    assert forall |p:Contribution| #[trigger] all.contains(p) <==> b.applies(p) by {
        if all.contains(p) {
            let i=all.lemma_contains_to_index(p);
            if i<older.len() {assert(older[i]==p);}
            else {assert(newer[i-older.len()]==p);}
        }
        if older.contains(p) {let i=older.lemma_contains_to_index(p);assert(all[i]==p);}
        if newer.contains(p) {let i=newer.lemma_contains_to_index(p);assert(all[older.len()+i]==p);}
    }
    assert forall |i:int,j:int| 0<=i<j<all.len() implies #[trigger] all[i]!=#[trigger] all[j] by {
        if i<older.len()<=j {
            assert(older.contains(all[i]));
            assert(newer.contains(all[j]));
        }
    }
}
}
