use crate::language::*;
use crate::jobs::{State, commit};
use vstd::prelude::*;

verus! {

pub open spec fn fresh(base: nat, width: nat) -> Env {
    Seq::new(width, |i: int| Cell { identity: (base + i) as nat })
}

pub open spec fn initializes(v: Data, width: nat) -> bool {
    forall |i: nat| i < width ==> #[trigger] v.lookup(i) is Atom
}

pub open spec fn enter(live: Store, bindings: Store, outer: Env, v: Data, pc: nat) -> Effect {
    let n = live.len();
    let m = bindings.len();
    if initializes(v, m) {
        let writes = Heap::new(|c: Cell| n <= c.identity < n + m,
            |c: Cell| v.lookup((c.identity - n) as nat)->Atom_0);
        let env = fresh(n, m) + outer;
        Effect { bindings, writes, ..jump(Closure { pc, env }, v) }
    } else { raise(Data::Atom(Atom::TypeError), None) }
}

pub proof fn activation(s: State, bs: Store, outer: Env, v: Data, pc: nat)
    requires s.ready.len() > 0, initializes(v, bs.len())
    ensures ({
        let e = Action::Enter(bs, pc).effect(outer, s.heap, v, s.issued, s.store, s.functions);
        let t = commit(s, e);
        let locals = fresh(s.store.len(), bs.len());
        &&& t.ready[0].call == (Closure { pc, env: locals + outer })
        &&& t.store =~= s.store + bs
        &&& forall |i: int| 0 <= i < bs.len() ==> {
            let c = #[trigger] locals[i];
            &&& c.identity == s.store.len() + i
            &&& c.binding(t.store) == bs[i]
            &&& Data::Atom(c.read(t.heap)) == v.lookup(i as nat)
        }
        &&& forall |c: Cell| c.live(s.store) ==> #[trigger] c.read(t.heap) == c.read(s.heap)
    })
{
    let e = enter(s.store, bs, outer, v, pc);
    let t = commit(s, e);
    assert(t.store =~= s.store + bs);
    let locals = fresh(s.store.len(), bs.len());
    assert forall |i: int| 0 <= i < bs.len() implies
        e.writes.contains_key(#[trigger] locals[i]) && locals[i].binding(t.store) == bs[i]
            && v.lookup(i as nat) is Atom by {
        assert(t.store[s.store.len() + i] == bs[i]);
    }
}

pub proof fn sharing(s: State, env: Env, a: Projection, b: Projection, i: int, j: int, x: Atom)
    requires s.ready.len() > 0, a.scoped(env.len()), b.scoped(env.len()),
        0 <= i < a.slots.len(), 0 <= j < b.slots.len()
    ensures ({
        let left = a.close(env);
        let right = b.close(env);
        let write = Action::Store(i as nat, Dest::Local(left.pc));
        let t = commit(s, write.effect(left.env, s.heap, Data::Atom(x), s.issued, s.store, s.functions));
        let c = right.env[j];
        &&& left.env[i] == env[a.slots[i] as int] && c == env[b.slots[j] as int]
        &&& c.read(t.heap) == if left.env[i] == c { x } else { c.read(s.heap) }
    })
{}

pub proof fn transitive<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    requires extends(a, b), extends(b, c)
    ensures extends(a, c)
{
    assert forall |i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
        assert(b[i] == a[i]);
    }
}

pub proof fn retain(f: Closure, arg: crate::structure::Shape, ctx: Context, next: Store)
    requires extends(ctx.store, next), f.accepts(ctx, arg)
    ensures f.accepts(ctx.at(next), arg)
{
    assert forall |i: int| 0 <= i < f.env.len() implies {
        let c = #[trigger] f.env[i];
        c.live(next) && c.binding(next) == ctx.code[f.pc as int].captures[i]
    } by {
        let k = f.env[i].identity as int;
        assert(next[k] == ctx.store[k]);
    }
}

pub proof fn retain_wait(w: Wait, ctx: Context, next: Store)
    requires extends(ctx.store, next), prepared(w, ctx)
    ensures prepared(w, ctx.at(next))
{
    assert forall |i: int| 0 <= i < w.len() implies
        (#[trigger] w[i]).fulfilled.accepts(ctx.at(next), crate::structure::Shape::Atom)
        && w[i].rejected.accepts(ctx.at(next), crate::structure::Shape::Atom) by {
        retain(w[i].fulfilled, crate::structure::Shape::Atom, ctx, next);
        retain(w[i].rejected, crate::structure::Shape::Atom, ctx, next);
    }
}

}
