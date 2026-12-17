#[cfg(verus_keep_ghost)]
use super::Delivery;
use super::cache::{AnswerPool, Answers, Query};
use super::slots::{self, Column, Cursor, Rows, Target};
use super::{
    EdgeId, IdxVec, InstanceId,
    events::Fact,
    scheduling::{Marks, Pending},
    subscriptions::{Cache, Readers, Store, Subscriptions},
};
use super::{Inventory, InventoryId, OriginId, Part, Property, Selector, property::Names};
use super::{
    Members, Provenance, walk,
    walk::{Difference, Step},
};
#[cfg(verus_keep_ghost)]
use crate::coverage::costed;
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as KeyView;
use perry_mir::scan::{Position, Scan};
use std::collections::{HashMap, HashSet};
#[cfg(verus_keep_ghost)]
use {crate::coverage::inserted, vstd::prelude::*};

#[cfg(not(verus_keep_ghost))]
mod inspection;
#[cfg(not(verus_keep_ghost))]
pub(super) use inspection::inspect;

pub(super) type Key = (Part, Property);
type Contribution = (InventoryId, Key);

pub(crate) trait Keys: KeyView {
    type Hasher: std::hash::BuildHasher + Default;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.entries()==seq![]))]
    fn empty() -> Self;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.entries()==self.entries()))]
    fn snapshot(&self) -> Self;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures final(self).entries()==add(old(self).entries(),key),out==!old(self).entries().contains(key),
            final(self).entries().len()<=usize::MAX,
    ))]
    fn offer(&mut self, key: Key) -> bool;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out==if index.offset()<self.entries().len(){Some(self.entries()[index.offset() as int])}else{None},
    ))]
    fn entry(&self, index: Position) -> Option<Key>;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out==if index<self.entries().len(){Some(self.entries()[index as int])}else{None},
            old(scan).issued(*final(scan),index),
    ))]
    fn key(&self, scan: &mut Scan, index: usize) -> Option<Key> {
        self.entry(scan.at(index))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires source.entries().len()<=usize::MAX,
        ensures final(self).entries()==queued(old(self).entries(),source.entries()),
            final(reads).traversed(*old(reads),1+source.entries().len()),
    ))]
    fn append_keys(&mut self, source: &Self, reads: &mut Scan) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=source.entries().len()<=usize::MAX,
                self.entries()==queued(old(self).entries(),source.entries().take(i as int)),
                reads.traversed(*old(reads),i as nat),
            decreases source.entries().len()-i,
        ))]
        loop {
            let Some(key) = source.key(reads, i) else {
                proof! { assert(source.entries().take(i as int) =~= source.entries()); }
                return;
            };
            proof! { next_key(source.entries(),i as int); }
            self.offer(key);
            i += 1;
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures out==cross(input),out.0==input.0,cross(out)==out,
))]
fn forwarded(input: Key) -> Key {
    (input.0, input.1.unresolved())
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Input {
    Descriptor(Key),
    Inspection(InventoryId),
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Growth {
    Duplicate,
    Local,
    Forward(Input),
}

pub(super) struct Descriptors<S> {
    pub(super) local: S,
    pub(super) image: Option<Box<S>>,
    #[cfg(verus_keep_ghost)]
    attempts: Ghost<nat>,
    #[cfg(verus_keep_ghost)]
    overhead: Ghost<nat>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: Keys> Descriptors<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.empty()))]
    pub(super) fn new() -> Self {
        proof! {exact_image(seq![]);}
        Self {
            local: S::empty(),
            image: None,
            #[cfg(verus_keep_ghost)]
            attempts: verus_exec_expr!(Ghost(0nat)),
            #[cfg(verus_keep_ghost)]
            overhead: verus_exec_expr!(Ghost(0nat)),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).valid(),ensures old(self).accepted(*final(self),key,out),
    ))]
    pub(super) fn insert(&mut self, key: Key) -> Growth {
        proof! {
            self.attempts@=self.attempts@+1;
            extend_summary(self.local.entries(),key);
            inserted(self.local.entries(),key,add(self.local.entries(),key));
        }
        let projected = forwarded(key);
        if key != projected && self.image.is_none() {
            proof! {
                unprojected(self.local.entries(),key);
                self.overhead@=self.local.entries().len();
            }
            self.image = Some(Box::new(self.local.snapshot()));
        }
        if !self.local.offer(key) {
            return Growth::Duplicate;
        }
        if let Some(keys) = &mut self.image {
            proof! {self.overhead@=self.overhead@+1;}
            if !keys.offer(projected) {
                return Growth::Local;
            }
        }
        Growth::Forward(Input::Descriptor(projected))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures out.entries()==self.visible(),
    ))]
    pub(super) fn exported(&self) -> &S {
        match &self.image {
            Some(keys) => keys,
            None => &self.local,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    ensures out==observes(types,selector,keys@),
        out==observes(types,selector,summary(keys@)),
))]
pub(super) fn overlaps<T: Names>(types: &T, keys: &[Key], selector: Selector) -> bool {
    proof! {factor_lookup(types,selector,keys@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(it=>
        invariant it.seq().unref()==keys@,observes(types,selector,keys@)==observes(types,selector,summary(keys@)),
            !observes(types,selector,keys@.take(it.index@)),
    ))]
    for &(part, key) in keys {
        proof! {assert(keys@[it.index@]==(part,key));}
        if selector.overlaps(Selector::Member(part, key), types) {
            proof! {assert(keys@.contains((part,key)));}
            return true;
        }
        proof! {
            let a=keys@.take(it.index@);
            let b=keys@.take(it.index@+1);
            assert(b =~= a.push((part,key)));
            inserted(a,(part,key),b);
            if observes(types,selector,b) {
                let k=choose|k:Key| #[trigger] b.contains(k) && matches_slot(types,selector,Selector::Member(k.0,k.1));
                assert(b.to_set().contains(k));
                assert(a.contains(k));
            }
        }
    }
    proof! {assert(keys@.take(keys@.len() as int) =~= keys@);}
    false
}

type Address = (OriginId, Inventory);

macro_rules! row {
    ($($field:ident:$ty:ty,)*) => {
        pub(super) struct Row<S:Keys> {
            $(pub(super) $field:$ty,)*
            #[cfg(verus_keep_ghost)]
            origin:Ghost<OriginId>,
            #[cfg(verus_keep_ghost)]
            requests:Ghost<nat>,
        }
        #[cfg(test)]
        impl<S:Keys+super::Records> Row<S> {
            pub(super) fn records(&self)->usize {
                use super::Records;
                0 $(+ self.$field.records())*
            }
        }
        #[cfg(verus_keep_ghost)]
        verus! {
            impl<S:Keys> Row<S> {
                spec fn occupied(self)->nat {0nat $(+self.$field.cells())*}
            }
        }
    };
}

row! {
    kind:Inventory,
    keys:Descriptors<S>,
    consumers:HashSet<InventoryId,S::Hasher>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: Keys> Row<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires hashes::<S>(),keys.valid(),
        ensures out.safe(),out.view().address==address,out.view().local==keys.local.entries(),out.view().d()==0,
            out.view().visible==keys.visible(),out.view().offers==keys.attempts@,out.view().overhead==keys.overhead(),
    ))]
    fn new(address: Address, keys: Descriptors<S>) -> Self {
        let consumers = HashSet::default();
        proof! {assert(consumers@.len()==0);}
        Self {
            kind: address.1,
            keys,
            consumers,
            #[cfg(verus_keep_ghost)]
            origin: verus_exec_expr!(Ghost(address.0)),
            #[cfg(verus_keep_ghost)]
            requests: verus_exec_expr!(Ghost(0nat)),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).safe(),
        ensures space() ==> final(self).view().compact(),
            final(self).valid_row(),scheduled(old(self).view(),final(self).view(),input,planned(out)),
            (out is Duplicate)==old(self).view().includes(input),
    ))]
    fn admit(&mut self, input: Input) -> Growth {
        let growth = match input {
            Input::Descriptor(key) => self.keys.insert(key),
            Input::Inspection(target) => {
                proof! {self.requests@=self.requests@+1;}
                if self.consumers.insert(target) {
                    Growth::Forward(input)
                } else {
                    Growth::Duplicate
                }
            }
        };
        proof! {schedule(old(self).view(),self.view(),input,growth);}
        growth
    }
}

struct Batch {
    items: Vec<Contribution>,
    reads: Scan,
}

impl<S: Keys> Row<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires self.safe(),self.view().visible.contains(key),sound(self.view(),old(out).items@),
        ensures sends(old(out).items@,final(out).items@,key,self.consumers@),
            final(out).items@.len()==old(out).items@.len()+self.view().d(),
            sound(self.view(),final(out).items@),final(out).reads==old(out).reads,
    ))]
    fn broadcast(&self, key: Key, out: &mut Batch) {
        #[cfg_attr(verus_keep_ghost,verus_spec(it=>
            invariant
                self.view().visible.contains(key),sound(self.view(),out.items@),
                out.reads==old(out).reads,
                it.seq().unref().to_set()==self.consumers@,it.seq().len()==self.view().d(),
                out.items@.len()==old(out).items@.len()+it.index@,
                sends(old(out).items@,out.items@,key,it.seq().unref().take(it.index@).to_set()),
                it.index@==it.seq().len() ==> it.seq().unref().take(it.index@) =~= it.seq().unref(),
        ))]
        for &consumer in self.consumers.iter() {
            proof! {
                let targets=it.seq().unref();
                let seen=targets.take(it.index@);
                assert(targets[it.index@]==consumer);
                assert(targets.take(it.index@+1) =~= seen.push(consumer));
                seen.lemma_push_to_set_commute(consumer);
                sending(self.view(),old(out).items@,out.items@,key,seen.to_set(),consumer);
            }
            out.items.push((consumer, key));
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires self.safe(), input.valid(self.view()),old(out).items@.len()==0,
        ensures
            costed() ==> final(out).measured(old(out).reads,input,self.view()),
            input.emits(self.view(),final(out).items@),
            if let Input::Inspection(target)=input {delivered_keys(final(out).items@,target)==self.view().visible}else{true},
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn contributions(&self, input: Input, out: &mut Batch) {
        match input {
            Input::Descriptor(key) => {
                self.broadcast(key, out);
                proof! {assert(old(out).items@ =~= seq![]);}
            }
            Input::Inspection(target) => {
                let scan = self.keys.exported();
                let mut i = 0;
                proof! {factor(seq![],self.view().local);}
                #[cfg_attr(verus_keep_ghost,verus_spec(
                    invariant
                        self.safe(),input==Input::Inspection(target),self.consumers@.contains(target),
                        summary(scan.entries())==self.view().visible,
                        delivered_keys(out.items@,target)==summary(scan.entries().take(i as int)),
                        i<=scan.entries().len()<=usize::MAX,
                        sound(self.view(),out.items@),
                        costed() ==> out.reads.traversed(old(out).reads,i as nat),
                        costed() ==> out.items@.len()==i,
                    decreases scan.entries().len()-i,
                ))]
                while let Some(key) = scan.key(&mut out.reads, i) {
                    proof_decl! { let ghost prev=out.items@; }
                    proof! {selector(scan.entries(),self.view(),i as int);}
                    out.items.push((target, key));
                    proof! {expanded(self.view(),scan.entries(),i as int,target,prev,out.items@);}
                    i += 1;
                }
                proof! {assert(i==scan.entries().len());assert(scan.entries().take(i as int) =~= scan.entries());}
            }
        }
        proof! {reported(input,self.view(),out.items@);}
    }
}

type Job = (InventoryId, Input);
type Context = (EdgeId, InventoryId);

type Demands = [Option<InventoryId>; 2];

pub(crate) struct Inventories<S: Keys> {
    #[cfg(verus_keep_ghost)]
    problem: Ghost<Problem>,
    #[cfg(verus_keep_ghost)]
    work: Ghost<int>,
    #[cfg(verus_keep_ghost)]
    offers: Ghost<nat>,
    #[cfg(verus_keep_ghost)]
    high: Ghost<int>,
    pub(super) index: IdxVec<OriginId, Demands>,
    pub(super) rows: IdxVec<InventoryId, Row<S>>,
    pub(super) pending: Vec<Job>,
    pub(super) buffer: Vec<Contribution>,
    pub(super) connected: HashMap<Context, Members, S::Hasher>,
    #[cfg(test)]
    pub(crate) contributions: usize,
    #[cfg(test)]
    pub(crate) origins_examined: usize,
    #[cfg(test)]
    pub(crate) words_examined: usize,
    #[cfg(test)]
    pub(crate) partitions: usize,
}

#[cfg(not(verus_keep_ghost))]
impl<S: Keys> Default for Inventories<S> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: Keys> Inventories<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires Self::foundations(),ensures out.empty(),
    ))]
    fn new() -> Self {
        let graph = Self {
            index: IdxVec::new(),
            rows: IdxVec::new(),
            pending: Vec::new(),
            buffer: Vec::new(),
            connected: HashMap::default(),
            #[cfg(test)]
            contributions: 0,
            #[cfg(test)]
            origins_examined: 0,
            #[cfg(test)]
            words_examined: 0,
            #[cfg(test)]
            partitions: 0,
            #[cfg(verus_keep_ghost)]
            problem: verus_exec_expr!(Ghost(Problem { base: Seq::empty() })),
            #[cfg(verus_keep_ghost)]
            work: verus_exec_expr!(Ghost(0int)),
            #[cfg(verus_keep_ghost)]
            offers: verus_exec_expr!(Ghost(0nat)),
            #[cfg(verus_keep_ghost)]
            high: verus_exec_expr!(Ghost(0int)),
        };
        proof! {
            assert(graph@.rows =~= seq![]);
            assert(graph@.ready());
            assert(graph@.covered(seq![]));
            solve(graph.problem@,graph@);
            assert(graph@.discharged() =~= ISet::<Derivation>::empty());
            if costed(){budget(graph.problem@,graph);}
        }
        graph
    }
}
impl<S: Keys> Inventories<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.ready(),
        ensures self.located(address,out),
    ))]
    pub(super) fn find(&self, address: Address) -> Option<InventoryId> {
        proof! {self.location(address);}
        self.index.get(address.0)?[address.1.index()]
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).established(),old(self).available(address),keys.valid(),
        ensures old(self).registered(*final(self),address,keys,out),
    ))]
    pub(super) fn register(&mut self, address: Address, keys: Descriptors<S>) -> InventoryId {
        proof! {
            self.problem@=self.problem@.with_origin(address,keys.local.entries().to_set());
            self.offers@=self.offers@+keys.attempts@;
            self.work@=self.work@+keys.attempts@;
        }
        let id = self.rows.push(Row::new(address, keys));
        let demands = self.index.slot_with(
            address.0,
            #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==[None,None]))]
            || -> Demands { [None, None] },
        );
        demands[address.1.index()] = Some(id);
        proof! {
            let g=self@;
            let prior=old(self)@;
            assert forall|i:int| 0<=i<self.rows@.len() implies #[trigger] self.rows@[i].safe() by {
                if i<id.0 {assert(self.rows@[i]==old(self).rows@[i]);}
            }
            assert(g.rows.drop_last() =~= prior.rows);
            assert forall|i:OriginId| i!=address.0 implies #[trigger] at(g.index,i)==at(prior.index,i) by {
                if i.0<g.index.len() {
                    if i.0<prior.index.len() {
                        assert(g.index[i.0 as int]==prior.index[i.0 as int]);
                    } else {assert(g.index[i.0 as int]==[None,None]);}
                }
            }
            registration(prior,g,old(self).problem@,address,keys.local.entries().to_set(),id);
            self.high@=peak(g,0,self.high@);
            if costed(){budget(self.problem@,*self);}
        }
        id
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(readers).ready(),self.has(id),
        ensures out.entries()==self.local(id),
            crate::subscriptions::added(*old(readers),*final(readers),Fact::Inventory(id),reader,true),
    ))]
    pub(super) fn read<L: Readers, C: Cache>(
        &self,
        readers: &mut Subscriptions<L, C>,
        reader: InstanceId,
        id: InventoryId,
    ) -> &S {
        readers.project(reader, Fact::Inventory(id));
        &self.rows.at(id).keys.local
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).valid(),old(self)@.ready(),old(self)@.accepts(source,input),
            old(readers).ready(),old(pending).ready(),
        ensures admitted(old(self)@,final(self)@,source,input),final(self).valid(),
            wave(old(self)@,*old(readers),*old(pending)).wakes(wave(final(self)@,*final(readers),*final(pending))),
            old(self).problem==final(self).problem,old(self).offers==final(self).offers,
            old(self).work==final(self).work,old(self).high==final(self).high,old(self).connected==final(self).connected,
    ))]
    fn offer<L: Readers, C: Cache, B: Marks>(
        &mut self,
        readers: &mut Subscriptions<L, C>,
        pending: &mut Pending<B>,
        source: InventoryId,
        input: Input,
    ) {
        let growth = self.rows.at_mut(source).admit(input);
        if let Growth::Forward(delta) = growth {
            self.pending.push((source, delta));
        }
        let fresh = !matches!(growth, Growth::Duplicate);
        if fresh && matches!(input, Input::Descriptor(_)) {
            readers.mark(pending, Fact::Inventory(source));
        }
        proof! {
            let a=old(self)@;
            let b=self@;
            assert forall|i:int| 0<=i<self.rows@.len() implies #[trigger] self.rows@[i].safe() by {
                if i!=source.0 {assert(self.rows@[i]==old(self).rows@[i]);}
            }
            assert(b.rows =~= a.rows.update(source.0 as int,b.rows[source.0 as int]));
            assert(advanced(a,b,source,input));
            wave(a,*old(readers),*old(pending)).notified(wave(b,*readers,*pending),source,input);
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).established(),old(self).accepts(source,input),old(readers).ready(),old(pending).ready(),
        ensures old(self).propagated(*final(self),*old(readers),*final(readers),*old(pending),*final(pending),source,input),
    ))]
    pub(super) fn propagate<L: Readers, C: Cache, B: Marks>(
        &mut self,
        readers: &mut Subscriptions<L, C>,
        pending: &mut Pending<B>,
        source: InventoryId,
        input: Input,
    ) {
        proof_decl! { let ghost a=wave(self@,*readers,*pending); }
        self.offer(readers, pending, source, input);
        proof! {
            self.offers@=self.offers@+1;
            assert(seq![] =~= Seq::<Contribution>::empty().skip(0));
            cover_offer(a.g,self@,source,input,seq![],0);
            seed(self.problem@,a.g,self@,source,input);
            bounded_output(self.problem@,a.g,self@,source,input);
            self.problem@=self.problem@.add(source,input);
            self.high@=peak(self@,0,self.high@);
        }
        let mut batch = Batch {
            items: Vec::new(),
            reads: Scan::new(),
        };
        std::mem::swap(&mut self.buffer, &mut batch.items);
        proof_decl! { let ghost mut done=0nat; }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                a==wave(old(self)@,*old(readers),*old(pending)),
                old(self).draining(*self,a,wave(self@,*readers,*pending),source,input,done,0),
                self@.covered(seq![]),
                batch.items@.len()==0,batch.reads.probes()==0,
            decreases self@.capacity(),self@.queue.len(),
        ))]
        loop {
            proof_decl! { let ghost start=self@; }
            let Some((origin, delta)) = self.pending.pop() else {
                self.buffer = batch.items;
                proof! {
                    assert(self@==start);
                    solve(self.problem@,self@);
                    self.high@=peak(self@,0,self.high@);
                    self.work@=self.work@+1+done+self@.total().probes-a.g.total().probes;
                    if costed(){a.charged(wave(self@,*readers,*pending),*self);}
                }
                return;
            };
            proof! {
                pop(a.g,start,done,self@,origin,delta);
                a.rearrange(wave(start,*readers,*pending),wave(self@,*readers,*pending));
                assert(valid_at(start.rows,origin.0 as int));
            }
            proof_decl! { let ghost base=batch.reads; }
            self.rows.at(origin).contributions(delta, &mut batch);

            proof! {
                discharge(old(self).problem@,self.problem@,start,self@,origin,delta,batch.items@);
                necessary_work(self.problem@,start,origin,delta,batch.items@);
                self.high@=peak(self@,batch.items@.len(),self.high@);
                if costed(){batch.account(base,delta,start.rows[origin.0 as int]);}
                done=done+batch.cost(delta);
                assert forall|j:int| 0<=j<batch.items@.len() implies #[trigger] batch.items@[j].0.0<a.g.rows.len() by {
                    assert(start.rows[origin.0 as int].consumers.contains(batch.items@[j].0));
                }
            }
            #[cfg_attr(verus_keep_ghost,verus_spec(it=>
                invariant
                    a==wave(old(self)@,*old(readers),*old(pending)),
                    old(self).draining(*self,a,wave(self@,*readers,*pending),source,input,done,batch.items@.len()-it.index@),
                    progresses(start,self@),self@.descriptors_only(),
                    self@.covered(batch.items@.skip(it.index@)),
                    costed() ==> batch.items@.len()<=self@.total().facts+self@.total().edges,
                    it.seq().unref()==batch.items@,
                    forall|j:int| 0<=j<batch.items@.len() ==> {
                        &&& #[trigger] batch.items@[j].0.0<a.g.rows.len()
                        &&& batch.items@[j].1==cross(batch.items@[j].1)
                        &&& self.problem@.necessary(batch.items@[j].0.0 as int,batch.items@[j].1)
                    },
            ))]
            for &(target, key) in batch.items.as_slice() {
                #[cfg(test)]
                {
                    self.contributions += 1;
                }
                proof_decl! { let ghost b=wave(self@,*readers,*pending); }
                proof! {assert((target,key)==batch.items@[it.index@]);}
                self.offer(readers, pending, target, Input::Descriptor(key));
                proof! {
                    a.consecutive(b,wave(self@,*readers,*pending));
                    cover_offer(b.g,self@,target,Input::Descriptor(key),batch.items@,it.index@);
                    extend(self.problem@,b.g,self@,(target,key));
                    self.high@=peak(self@,batch.items@.len(),self.high@);
                }
            }
            proof! {
                assert(batch.items@.skip(batch.items@.len() as int) =~= seq![]);
            }
            batch.items.clear();
            batch.reads = Scan::new();
        }
    }
}

impl Inventory {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.column()))]
    pub(super) fn index(self) -> usize {
        self as usize
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(part!=Part::Data || self==Inventory::Own)))]
    pub(super) fn includes(self, part: Part) -> bool {
        self == Self::Own || part != Part::Data
    }
}

impl<S: Keys> Inventories<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires old(self).established(),old(readers).ready(),old(pending).ready(),
        ensures old(self).published(*final(self),*old(readers),*final(readers),*old(pending),*final(pending),source,key,2),
    ))]
    pub(super) fn publish_property<L: Readers, C: Cache, B: Marks>(
        &mut self,
        readers: &mut Subscriptions<L, C>,
        pending: &mut Pending<B>,
        source: OriginId,
        key: Key,
    ) {
        proof! {self.unpublished(*readers,*pending,source,key);}
        #[cfg_attr(verus_keep_ghost,verus_spec(it=>
            invariant it.seq()==seq![Inventory::Own,Inventory::Accessors],
                old(self).published(*self,*old(readers),*readers,*old(pending),*pending,source,key,it.index@),
        ))]
        for kind in [Inventory::Own, Inventory::Accessors] {
            proof_decl! { let ghost prev=(*self,*readers,*pending); }
            let requested = if kind.includes(key.0) {
                self.find((source, kind))
            } else {
                None
            };
            if let Some(id) = requested {
                self.propagate(readers, pending, id, Input::Descriptor(key));
            }
            proof! {
                old(self).published_next(*old(readers),*old(pending),prev.0,prev.1,prev.2,*self,*readers,*pending,
                    source,key,kind,it.index@);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: Keys> Descriptors<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires column.well_formed(),
        ensures out.seeded(column,kind),
    ))]
    pub(super) fn seed<R: Rows>(column: Column<'_, R>, kind: Inventory) -> Self {
        let mut keys = Self::new();
        let mut cursor = Cursor::all(column.head);
        proof_decl! { let ghost mut visits=0nat; }
        proof! {column.opened(cursor);keys.first(column,kind,cursor);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant slots::valid(column.table.records()),cursor.follows(column.table.records(),column.target),
                keys.collecting(column,kind,cursor,visits),
            ensures cursor.limit()==0,
            decreases cursor.limit(),
        ))]
        while let Some((rest, row)) = cursor.next(column.table) {
            proof_decl! { let ghost prior=keys; }
            match row.address.1 {
                Selector::Member(part, name) if kind.includes(part) => {
                    keys.insert((part, name));
                }
                _ => {}
            }
            proof! {prior.scanned(keys,column,kind,cursor,rest,row,visits);visits=visits+1;}
            cursor = rest;
        }
        keys
    }
}

pub(super) trait Tables: Sized {
    type Fields: Keys;
    type List: Readers;
    type Pool: AnswerPool<Fields = Self::Fields>;
    type Values: Store;
    type Bitmap: Marks;
    type Address;
    type Entry;
    type Index: Rows;
    type Sets: walk::Sets;
}

pub(super) type Memory<H> = Answers<<H as Tables>::Pool, <H as Tables>::Values>;

pub(super) type Network<'a, H> = (
    &'a mut Inventories<<H as Tables>::Fields>,
    &'a mut Subscriptions<<H as Tables>::List, Memory<H>>,
    &'a mut Pending<<H as Tables>::Bitmap>,
);

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as CatalogModel;

pub(super) trait Catalog: Tables + CatalogModel {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures *out.0==old(self).graph(),*out.1==old(self).subscriptions(),*out.2==old(self).worklist(),
            *final(out.0)==final(self).graph(),*final(out.1)==final(self).subscriptions(),*final(out.2)==final(self).worklist(),
            old(self).sources()==final(self).sources(),
    ))]
    fn network(&mut self) -> Network<'_, Self>;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires id.0<self.sources().objects.len(),
        ensures self.sources().describes(id,*out.0,out.1),
    ))]
    fn source(&self, id: OriginId) -> (&slots::Object<Self::Address, Self::Entry>, &Self::Index);

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.universe()==self.sources().sets))]
    fn sets(&self) -> &Self::Sets;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires traversable(old(self),reader,(bases,Inventory::Accessors)),
        ensures traced(old(self),final(self),reader,bases,out),
    ))]
    fn ancestors(&mut self, reader: InstanceId, bases: Provenance) -> Provenance;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires traversable(old(self),reader,query),
        ensures selected(old(self),final(self),reader,query,out),
    ))]
    fn inventory_sources(&mut self, reader: InstanceId, query: Query) -> (Members, Option<Key>) {
        let (bases, kind) = query;
        match kind {
            Inventory::Own => (
                bases.members(),
                if bases.is_open() {
                    Some((Part::Data, Property::Any))
                } else {
                    None
                },
            ),
            Inventory::Accessors => (self.ancestors(reader, bases).members(), None),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires access(old(self)),id.0<old(self).sources().objects.len(),!old(self).sources().object(id).invoke,
        ensures shared(old(self),final(self),id),
    ))]
    fn publish(&mut self, id: OriginId);

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires id.0<old(self).sources().objects.len(),old(keys).valid(),
        ensures state(old(self))==state(final(self)),
            old(self).sources().object(id).with_classes(*old(keys),*final(keys)),
    ))]
    fn inherited(&mut self, id: OriginId, keys: &mut Descriptors<Self::Fields>);

    #[cfg_attr(verus_keep_ghost,verus_spec(id=>
        requires access(old(self)),source.0<old(self).sources().objects.len(),
            old(self).graph().room(),
        ensures requested(old(self),final(self),(source,kind),id),
    ))]
    fn request_inventory(&mut self, source: OriginId, kind: Inventory) -> InventoryId {
        let address = (source, kind);
        let (graph, readers, _) = self.network();
        if let Some(id) = graph.find(address) {
            return id;
        }
        let delivery = readers.delivery(Fact::Origin(source));
        let (object, table) = self.source(source);
        let column = Column {
            table,
            target: Target::Named(source),
            head: object.slots,
        };
        let mut keys = Descriptors::seed(column, kind);
        if object.accepts_caller_properties(delivery) {
            if !matches!(object.name, slots::Origin::Invoke(_)) {
                self.publish(source);
            }
            proof_decl! { let ghost prior=*self; }
            let (_, readers, pending) = self.network();
            readers.mark(pending, Fact::Origin(source));
            proof! { issue(old(self),&prior,self,source); }
        }
        if kind == Inventory::Accessors {
            self.inherited(source, &mut keys);
        }
        let id = self.network().0.register(address, keys);
        proof! {
            self.graph().location(address);
            assert(self.graph().located(address,Some(id)));
            assert forall|k:Key| #[trigger] self.graph().local(id).to_set().contains(k)==old(self).sources().selects(address,k) by {}
        }
        id
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires connectable(old(host),ctx,inputs),
        ensures connected(old(host),final(host),ctx,inputs),
            costed() ==> out.bounded(old(host).sources().sets,change(old(host),ctx,inputs),27),
    ))]
pub(super) fn connect<H: Catalog>(host: &mut H, ctx: Context, inputs: Members) -> Visits {
    let target = ctx.1;
    let (graph, _, _) = host.network();
    let kind = graph.rows.at(target).kind;
    let prior = graph
        .connected
        .insert(ctx, inputs)
        .unwrap_or(Members::Empty);
    proof! {
        assert(graph.connected@==old(host).graph().connected@.insert(ctx,inputs));
        assert(graph@==old(host).graph()@);
    }
    let delta = Difference {
        current: inputs,
        prior,
    };
    proof! {begin_links(old(host),host,ctx,inputs,delta,kind);}
    proof_decl! { let ghost start=*host; }
    let visits = attach(host, target, kind, delta);
    proof! {
        linked_sources(old(host),&start,host,ctx,inputs);
        visits.ceiling(old(host).sources().sets,delta,27);
    }
    visits
}

pub(super) struct Visits {
    #[cfg(verus_keep_ghost)]
    cost: Ghost<LinkWork>,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires accepts_sources(old(host),target,kind,delta,27),
    ensures wired(old(host),final(host),target,delta.required(old(host).sources().sets)),
        costed() ==> out.bounded(old(host).sources().sets,delta,delta.rank(old(host).sources().sets)),
    decreases delta.rank(old(host).sources().sets),
))]
fn attach<H: Catalog>(
    host: &mut H,
    target: InventoryId,
    kind: Inventory,
    delta: Difference,
) -> Visits {
    #[cfg(test)]
    {
        host.network().0.partitions += 1;
    }
    proof_decl! { let ghost depth=delta.rank(host.sources().sets); }
    match delta.partition(host.sets()) {
        Step::Done => {
            proof! {idle(host,target,delta.required(host.sources().sets));}
            Visits {
                #[cfg(verus_keep_ghost)]
                cost: verus_exec_expr!(Ghost(LinkWork {
                    groups: 1,
                    reads: 0,
                    calls: 0
                })),
            }
        }
        Step::Split(left, right) => {
            proof! {descend(host,host,target,kind,delta,depth,left);}
            let _a = attach(host, target, kind, left);
            proof_decl! { let ghost mid=*host; }
            proof! {descend(old(host),host,target,kind,delta,depth,right);}
            let _b = attach(host, target, kind, right);
            proof! {reunite(old(host),&mid,host,target,delta,depth,left,right,_a,_b);}
            Visits {
                #[cfg(verus_keep_ghost)]
                cost: verus_exec_expr!(Ghost(_a.cost@.plus(_b.cost@))),
            }
        }
        Step::Scan => scan(host, target, kind, delta),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires accepts_sources(old(host),target,kind,delta,delta.rank(old(host).sources().sets)),
        delta.planned(old(host).sources().sets,delta.rank(old(host).sources().sets),Step::Scan),
    ensures wired(old(host),final(host),target,delta.required(old(host).sources().sets)),
        costed() ==> out.bounded(old(host).sources().sets,delta,delta.rank(old(host).sources().sets)),
))]
fn scan<H: Catalog>(
    host: &mut H,
    target: InventoryId,
    kind: Inventory,
    delta: Difference,
) -> Visits {
    let mut ids = delta.current.walk();
    let mut prior = delta.prior.walk();
    proof_decl! { let ghost mut calls=0nat; let ghost mut rest=delta.required(host.sources().sets); }
    proof! {initial(host,target,kind,delta,delta.rank(old(host).sources().sets),ids,prior);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant accepts_sources(old(host),target,kind,delta,delta.rank(old(host).sources().sets)),
            delta.planned(old(host).sources().sets,delta.rank(old(host).sources().sets),Step::Scan),
            scanning(old(host),host,target,delta,ids,prior,rest,calls),
        decreases rest.len(),
    ))]
    loop {
        proof_decl! { let ghost start=(*host,ids,prior); }
        let Some(source) = ids.addition(&mut prior, host.sets()) else {
            #[cfg(test)]
            {
                host.network().0.words_examined += ids.probes + prior.probes;
            }
            proof! {finished_scan(old(host),host,target,delta,delta.rank(old(host).sources().sets),start.1,start.2,ids,prior,rest,calls);}
            return Visits {
                #[cfg(verus_keep_ghost)]
                cost: verus_exec_expr!(Ghost(LinkWork {
                    groups: 1,
                    reads: ids.probes() + prior.probes(),
                    calls: calls,
                })),
            };
        };
        proof! {available(old(host),host,target,kind,delta,delta.rank(old(host).sources().sets),start.1,start.2,rest,calls,source);}
        #[cfg(test)]
        {
            host.network().0.origins_examined += 1;
        }
        let id = host.request_inventory(source, kind);
        proof_decl! { let ghost prev=*host; }
        let (g, r, p) = host.network();
        g.propagate(r, p, id, Input::Inspection(target));
        proof! {
            attached(old(host),target,kind,delta,delta.rank(old(host).sources().sets),&start.0,start.1,start.2,source,&prev,id,host,ids,prior,rest,calls);
            calls=calls+1;
            rest=rest.remove(source);
        }
    }
}
