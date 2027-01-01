use crate::language::*;
use vstd::prelude::*;

verus! {

pub open spec fn fresh(store: Store) -> Cell { Cell { identity: store.len() } }

pub proof fn extend(store: Store, heap: Heap, b: Binding)
    requires valid_heap(heap, store)
    ensures
        !fresh(store).live(store),
        !heap.contains_key(fresh(store)),
        fresh(store).binding(store.push(b)) == b,
        fresh(store).live(store.push(b)),
        valid_heap(heap, store.push(b)),
        forall |c: Cell| c.live(store) ==> c != fresh(store) && c.live(store.push(b))
            && #[trigger] c.binding(store.push(b)) == c.binding(store)
{
    let next = store.push(b);
    assert(next[store.len() as int] == b);
    if heap.contains_key(fresh(store)) {
        assert(fresh(store).admits(store, heap[fresh(store)]));
    }
    assert forall |c: Cell| c.live(store) implies c != fresh(store) && c.live(next)
        && #[trigger] c.binding(next) == c.binding(store) by {
        assert(next[c.identity as int] == store[c.identity as int]);
    }
    assert forall |c: Cell| heap.contains_key(c) implies c.admits(next, #[trigger] heap[c]) by {
        assert(c.admits(store, heap[c]));
    }
}

pub proof fn write(store: Store, heap: Heap, c: Cell, v: Atom)
    requires valid_heap(heap, store), c.admits(store, v)
    ensures
        valid_heap(heap.insert(c, v), store),
        forall |a: Cell| #[trigger] a.read(heap.insert(c, v)) ==
            if a == c { v } else { a.read(heap) }
{
    let out = heap.insert(c, v);
    assert forall |a: Cell| out.contains_key(a) implies a.admits(store, #[trigger] out[a]) by {
        if a != c { assert(a.admits(store, heap[a])); }
    }
}

pub struct Activation { pub store: Store, pub heap: Heap, pub local: Cell }

pub open spec fn allocate(store: Store, heap: Heap, b: Binding, v: Atom) -> Activation {
    let c = fresh(store);
    Activation { store: store.push(b), heap: heap.insert(c, v), local: c }
}

pub proof fn activate(store: Store, heap: Heap, b: Binding, v: Atom)
    requires valid_heap(heap, store), b.domain.contains(Data::Atom(v))
    ensures ({
        let a = allocate(store, heap, b, v);
        &&& valid_heap(a.heap, a.store)
        &&& a.local.live(a.store) && !a.local.live(store)
        &&& a.local.binding(a.store) == b && a.local.read(a.heap) == v
        &&& forall |c: Cell| c.live(store) ==> c != a.local && c.live(a.store)
            && #[trigger] c.binding(a.store) == c.binding(store) && c.read(a.heap) == c.read(heap)
    })
{
    extend(store, heap, b);
    write(store.push(b), heap, fresh(store), v);
}

}
