use super::scan::{Position, Scan};
use super::{Inventory, InventoryId, OriginId, Part, Property};
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as KeyView;
use std::collections::HashSet;

pub(super) type Key = (Part, Property);
pub(super) type Contribution = (InventoryId, Key);
pub(super) type Job = (InventoryId, Input);

pub(crate) trait Keys: KeyView {
    type Hasher: std::hash::BuildHasher + Default;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.entries()==seq![]))]
    fn empty() -> Self;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.entries()==self.entries()))]
    fn snapshot(&self, access: Position<()>) -> Self;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        ensures offered(old(self),final(self),key.offset(),out),
    ))]
    fn offer(&mut self, key: Position<Key>) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == at(self,index.offset())))]
    fn entry(&self, index: Position) -> Option<Key>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == cross(input)))]
fn forwarded(input: Key) -> Key {
    (input.0, input.1.unresolved())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Input {
    Descriptor(Key),
    Inspection(InventoryId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Growth {
    Duplicate,
    Local,
    Forward(Input),
}

pub(super) struct Descriptors<S> {
    pub(super) local: S,
    pub(super) image: Option<Box<S>>,
    attempts: Scan<Key>,
    copies: Scan<()>,
    projected: Scan<Key>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: Keys> Descriptors<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.empty()))]
    pub(super) fn new() -> Self {
        proof! {exact_image(seq![]);}
        Self {
            local: S::empty(),
            image: None,
            attempts: Scan::new(),
            copies: Scan::new(),
            projected: Scan::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).valid(),ensures old(self).accepted(*final(self),key,out),
    ))]
    pub(super) fn insert(&mut self, key: Key) -> Growth {
        proof! {extend_summary(self.local.entries(),key);}
        let projected = forwarded(key);
        if key != projected && self.image.is_none() {
            self.image = Some(Box::new(self.local.snapshot(self.copies.probe(()))));
        }
        if !self.local.offer(self.attempts.probe(key)) {
            return Growth::Duplicate;
        }
        let new_export = match &mut self.image {
            Some(keys) => keys.offer(self.projected.probe(projected)),
            None => true,
        };
        if new_export {
            Growth::Forward(Input::Descriptor(projected))
        } else {
            Growth::Local
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.entries() == self.visible()))]
    pub(super) fn exported(&self) -> &S {
        match &self.image {
            Some(keys) => keys,
            None => &self.local,
        }
    }
}

pub(super) type Address = (OriginId, Inventory);

macro_rules! row {
    ($($field:ident:$ty:ty,)*) => {
        pub(super) struct Row<S:Keys> {
            $(pub(super) $field:$ty,)*
            requests:Scan<InventoryId>,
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
        requires hashes::<S>(), keys.valid(), ensures out.initial(address,keys),
    ))]
    pub(super) fn new(address: Address, keys: Descriptors<S>) -> Self {
        let consumers = HashSet::default();
        Self {
            kind: address.1,
            keys,
            consumers,
            requests: Scan::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(notify=>
        requires old(self).view().valid(),
        ensures space() ==> final(self).view().compact(),
            queued(old(self).view(),final(self).view(),input,source,old(pending)@,final(pending)@,notify),
    ))]
    pub(super) fn admit(
        &mut self,
        source: InventoryId,
        input: Input,
        pending: &mut Vec<Job>,
    ) -> bool {
        let growth = match input {
            Input::Descriptor(key) => self.keys.insert(key),
            Input::Inspection(target) => {
                if self.consumers.insert(self.requests.probe(target).index()) {
                    Growth::Forward(input)
                } else {
                    Growth::Duplicate
                }
            }
        };
        proof! {schedule(old(self).view(),self.view(),input,growth);}
        if let Growth::Forward(delta) = growth {
            pending.push((source, delta));
        }
        !matches!(growth, Growth::Duplicate) && matches!(input, Input::Descriptor(_))
    }
}

pub(super) struct Batch {
    pub(super) items: Vec<Contribution>,
    pub(super) reads: Scan,
}

impl<S: Keys> Row<S> {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires self.view().valid(),self.view().visible.contains(key),sound(self.view(),old(out).items@),
        ensures final(out).sent(self.view(),*old(out),key,self.consumers@,self.view().d() as int),
    ))]
    fn broadcast(&self, key: Key, out: &mut Batch) {
        #[cfg_attr(verus_keep_ghost,verus_spec(it=>
            invariant self.view().visible.contains(key),
                it.seq().unref().to_set()==self.consumers@,it.seq().len()==self.view().d(),
                out.sent(self.view(),*old(out),key,it.seq().unref().take(it.index@).to_set(),it.index@),
        ))]
        for &consumer in self.consumers.iter() {
            proof! {
                let targets=it.seq().unref();
                assert(targets[it.index@]==consumer);
                sending(self.view(),old(out).items@,out.items@,key,targets.take(it.index@).to_set(),consumer);
            }
            out.items.push((consumer, key));
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires self.view().valid(), input.valid(self.view()),old(out).items@.len()==0,
        ensures
            costed() ==> final(out).measured(old(out).reads,input,self.view()),
            input.emits(self.view(),final(out).items@),
            if let Input::Inspection(target)=input {delivered_keys(final(out).items@,target)==self.view().visible}else{true},
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(super) fn contributions(&self, input: Input, out: &mut Batch) {
        match input {
            Input::Descriptor(key) => {
                self.broadcast(key, out);
            }
            Input::Inspection(target) => {
                let scan = self.keys.exported();
                let mut i = 0;
                proof! {factor(seq![],self.view().local);}
                #[cfg_attr(verus_keep_ghost,verus_spec(
                    invariant input==Input::Inspection(target),
                        out.inspected(self.view(),scan.entries(),target,i),
                        costed() ==> out.reads.traversed(old(out).reads,i as nat),
                        costed() ==> out.items@.len()==i,
                    decreases scan.entries().len()-i,
                ))]
                while let Some(key) = scan.entry(out.reads.probe(i)) {
                    proof! {inspect_key(scan.entries(),self.view(),i as int,target,out.items@);}
                    out.items.push((target, key));
                    i += 1;
                }
            }
        }
        proof! {reported(input,self.view(),out.items@);}
    }
}
