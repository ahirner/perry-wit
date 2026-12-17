use crate::{transfer::KeyView, subscriptions::{Contents, CacheModel}};
use vstd::std_specs::hash::{hash_map_inv,obeys_key_model,builds_valid_hashers};

verus! {
pub(super) trait Slices<T>:Sized {
    spec fn slices(&self)->Map<T, Seq<Key>>;
}

impl<P:AnswerPool,H:BuildHasher,V> Memo<HashMap<Provenance, ShapeReads<P::Span>, H>, P, V> {
    pub(super) closed spec fn entry(self,q:Query)->Option<P::Span> {
        if self.shapes@.contains_key(q.0) { self.shapes@[q.0].inventory@[q.1.column()] } else {None}
    }

    pub(super) open spec fn result(self,q:Query)->Option<Seq<Key>> {
        match self.entry(q) { Some(span)=>Some(self.properties.slices()[span]),None=>None }
    }

    pub(super) closed spec fn defined(self)->bool {
        &&& builds_valid_hashers::<H>() && obeys_key_model::<Provenance>()
        &&& vstd::laws_eq::obeys_concrete_eq::<Provenance>()
    }

    pub(super) open spec fn valid(self)->bool {
        &&& self.defined() && hash_map_inv(&self.shapes)
        &&& forall |q:Query| #[trigger] self.entry(q).is_some() ==> self.properties.slices().contains_key(self.entry(q).unwrap())
    }

    pub(super) open spec fn saved(self,z:Self,q:Query,keys:Seq<Key>,span:P::Span)->bool {
        &&& z.valid() && z.entry(q)==Some(span)
        &&& z.properties.slices()[span]==keys
        &&& self.properties.slices().submap_of(z.properties.slices())
        &&& self.projections==z.projections
        &&& forall |t:Query| t!=q ==> #[trigger] z.entry(t)==self.entry(t)
    }
}
}

verus! {
impl<P:AnswerPool,H:BuildHasher,V:Store> Memo<HashMap<Provenance, ShapeReads<P::Span>, H>, P, V> {
    pub(super) proof fn cleared(self,prev:Self)
        requires prev.valid(),self.vacant(),
        ensures self.valid(),forall|q:Query| (#[trigger] self.entry(q)).is_none(),
    {}
}
}
