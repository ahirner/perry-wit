use vstd::std_specs::hash::{builds_valid_hashers,obeys_key_model,hash_set_inv,hash_map_inv};
use crate::worklist::space;

verus! {
trait Owned:Sized {spec fn cells(&self)->nat;}
impl Owned for Inventory {spec fn cells(&self)->nat {1}}
impl<S:Keys> Owned for Descriptors<S> {spec fn cells(&self)->nat {self.occupied()}}
impl<H> Owned for HashSet<InventoryId,H> {spec fn cells(&self)->nat {self@.len()}}
impl Owned for Vec<Key> {spec fn cells(&self)->nat {self@.len()}}

spec fn hashes<S:Keys>()->bool {
    builds_valid_hashers::<S::Hasher>() && obeys_key_model::<InventoryId>() &&
        vstd::laws_eq::obeys_concrete_eq::<InventoryId>()
}

struct Snapshot {
    address:Address,
    local:Seq<Key>,
    visible:Seq<Key>,
    consumers:Set<InventoryId>,
    overhead:nat,
    owned:nat,
    offers:nat,
}

impl<S:Keys> Row<S> {
    spec fn view(self)->Snapshot {
        Snapshot {
            address:(self.origin@,self.kind), local:self.keys.local.entries(),
            visible:self.keys.visible(), consumers:self.consumers@,
            overhead:self.keys.overhead(),owned:self.occupied(),
            offers:self.keys.attempts@+self.requests@,
        }
    }

    spec fn valid_row(self)->bool {
        hashes::<S>() && hash_set_inv(&self.consumers) && self.keys.valid()
    }

    spec fn safe(self)->bool {
        self.valid_row() && (space() ==> self.view().compact())
    }
}

impl Snapshot {
    spec fn compact(self) -> bool { self.owned <= 1 + 2*self.k() + self.d() }

    spec fn valid(self) -> bool {
        summarized(self.local,self.visible,self.overhead)
    }
    spec fn k(self) -> nat { self.local.len() }
    spec fn q(self) -> nat { self.visible.len() }
    spec fn d(self) -> nat { self.consumers.len() }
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
    spec fn includes(self, input: Input) -> bool {
        match input {
            Input::Descriptor(key) => self.local.contains(key),
            Input::Inspection(target) => self.consumers.contains(target),
        }
    }
    spec fn extends(self, prev: Snapshot, input: Input) -> bool {
        let fresh = !prev.includes(input);
        &&& self.address == prev.address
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
    spec fn valid(self, row: Snapshot) -> bool {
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

    spec fn work(self, row: Snapshot) -> int { 4 + 4*pairs(Some(self),row) }
}

spec fn pairs(plan: Option<Input>, row: Snapshot) -> int {
    match plan {
        None => 0,
        Some(Input::Descriptor(_)) => row.d() as int,
        Some(Input::Inspection(_)) => row.q() as int,
    }
}

spec fn scheduled(before: Snapshot, after: Snapshot, input: Input, plan: Option<Input>) -> bool {
    &&& after.extends(before, input)
    &&& plan == before.plan(input)
    &&& before.includes(input) ==> plan.is_none()
    &&& plan.is_some() ==> plan.unwrap().valid(after)
    &&& forall |p:Contribution| (plan.is_some() && #[trigger] plan.unwrap().due(after).contains(p))
            <==> (after.applies(p) && !before.applies(p))
    &&& after.offers == before.offers + 1
}

spec fn planned(result:Growth) -> Option<Input> {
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
        extend_summary(before.local,key);
        inserted(before.visible,cross(key),after.visible);
        assert(after.visible.to_set().contains(cross(key)));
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
    spec fn emits(self, row:Snapshot, trace:Seq<Contribution>) -> bool {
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
    assert forall |i:int| 0<=i<next.len() implies row.applies(#[trigger] next[i]) by {
        if i<trace.len() {assert(next[i]==trace[i]);}
    }
    assert forall |x:InventoryId| #[trigger] delivered_keys(next,x)==
        (if prior.insert(t).contains(x){add(delivered_keys(base,x),key)}else{delivered_keys(base,x)}) by {
        let v=delivered_keys(base,x);
        assert(v.push(key)[v.len() as int]==key);
        assert(delivered_keys(trace,x)==if prior.contains(x){add(v,key)}else{v});
    }
}

impl Batch {
    spec fn measured(self,start:Scan,input:Input,row:Snapshot)->bool {
        &&& self.items@.len()==pairs(Some(input),row)
        &&& self.reads.traversed(start,if input is Inspection {row.q()+1} else {0nat})
    }

    proof fn account(self,start:Scan,input:Input,row:Snapshot)
        requires row.valid(),self.measured(start,input,row),
        ensures self.cost(input)==start.probes()+input.work(row),
            self.reads.log().skip(start.probes() as int).no_duplicates(),
            input is Inspection && summary(row.local).len()<=1 ==> self.cost(input)<=start.probes()+8,
    {
        self.reads.exact(start,if input is Inspection{row.q()}else{0nat},input is Inspection);
    }

    spec fn cost(self,input:Input)->nat {
        self.reads.probes()+match input {
            Input::Descriptor(_)=>4+4*self.items@.len(),
            Input::Inspection(_)=>3+3*self.items@.len(),
        }
    }
}

proof fn selector(scan:Seq<Key>,s:Snapshot,i:int)
    requires s.valid(), summary(scan)==s.visible,0<=i<scan.len(),
    ensures s.visible.contains(cross(scan[i])),scan==s.visible ==> cross(scan[i])==scan[i],
{
    let key=scan[i];
    received(seq![],scan,cross(key));
    assert(scan.to_set().contains(key));
    if scan==s.visible {
        received(seq![],scan,key);
    }
}

proof fn expanded(s:Snapshot,scan:Seq<Key>,i:int,t:InventoryId,b:Seq<Contribution>,a:Seq<Contribution>)
    requires 0<=i<scan.len(),s.visible.contains(cross(scan[i])),s.consumers.contains(t),
        sound(s,b),a==b.push((t,cross(scan[i]))) || sends(b,a,cross(scan[i]),s.consumers) && sound(s,a),
    ensures sound(s,a),
        delivered_keys(b,t)==summary(scan.take(i)) ==> delivered_keys(a,t)==summary(scan.take(i+1)),
{
    if a==b.push((t,cross(scan[i]))) {
        sending(s,b,b,cross(scan[i]),Set::empty(),t);
    }
    assert(scan.take(i+1).drop_last() =~= scan.take(i));
}

spec fn destination(t:InventoryId)->spec_fn(Contribution)->Option<Key> {
    |c:Contribution| if c.0==t {Some(c.1)} else {None}
}

spec fn delivered_keys(v:Seq<Contribution>,t:InventoryId)->Seq<Key> {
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
