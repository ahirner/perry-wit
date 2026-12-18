use super::{
    Inventory, Members, Provenance,
    subscriptions::{Memo, Store},
    transfer::{Key, Keys},
};
use std::{collections::HashMap, hash::BuildHasher};
#[cfg(not(verus_keep_ghost))]
pub(in crate::engine::solve) trait Slices<T> {}
#[cfg(not(verus_keep_ghost))]
impl<T, P> Slices<T> for P {}

pub(super) type Answers<P, V> = Memo<
    HashMap<
        Provenance,
        ShapeReads<<P as AnswerPool>::Span>,
        <<P as AnswerPool>::Fields as Keys>::Hasher,
    >,
    P,
    V,
>;

pub(in crate::engine::solve) type Query = (Provenance, Inventory);

#[derive(Clone, Copy)]
pub(in crate::engine::solve) struct PropertyReads {
    pub(in crate::engine::solve) deferred: Members,
    pub(in crate::engine::solve) missing: Option<Provenance>,
}

#[derive(Default)]
pub(in crate::engine::solve) struct ShapeReads<T> {
    pub(in crate::engine::solve) chain: Option<Provenance>,
    pub(in crate::engine::solve) reads: Option<PropertyReads>,
    inventory: [Option<T>; 2],
}

pub(in crate::engine::solve) trait AnswerPool:
    Store + Slices<Self::Span>
{
    type Span: Copy;
    type Fields: Keys;
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures final(self).slices()[out]==keys.entries(),final(self).slices().contains_key(out),
            old(self).slices().submap_of(final(self).slices()),
    ))]
    fn append(&mut self, keys: Self::Fields) -> Self::Span;

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires self.slices().contains_key(span),
        ensures out@==self.slices()[span],
    ))]
    fn slice(&self, span: Self::Span) -> &[Key];
}

impl<P: AnswerPool, H: BuildHasher, V> Memo<HashMap<Provenance, ShapeReads<P::Span>, H>, P, V> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires self.valid(),
        ensures out==self.entry(query),
    ))]
    pub(super) fn cached(&self, query: Query) -> Option<P::Span> {
        let row = self.shapes.get(&query.0)?;
        row.inventory[query.1.index()]
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).valid(),
        ensures old(self).saved(*final(self),query,keys.entries(),out),
    ))]
    pub(super) fn remember(&mut self, query: Query, keys: P::Fields) -> P::Span {
        let span = self.properties.append(keys);
        self.shapes
            .entry(query.0)
            .or_insert(ShapeReads {
                chain: None,
                reads: None,
                inventory: [None, None],
            })
            .inventory[query.1.index()] = Some(span);
        proof! {
            assert forall|q:Query| q!=query implies #[trigger] self.entry(q)==old(self).entry(q) by {
                if q.0!=query.0 && self.shapes@.contains_key(q.0) { assert(self.shapes@[q.0]==old(self).shapes@[q.0]); }
            }
        }
        span
    }
}
