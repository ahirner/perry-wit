use crate::language::*;
use crate::schemes::{position, tuple};
use crate::jobs::{State, commit};
use crate::structure::Shape;
use vstd::prelude::*;

verus! {

// JS function objects are indexed by creation order, independently of captured cells.
pub struct FunctionId { pub index: nat }
pub type Functions = Seq<Closure>;

impl FunctionId {
    pub open spec fn live(self, objects: Functions) -> bool { self.index < objects.len() }

    pub open spec fn entry(self, objects: Functions) -> Closure { objects[self.index as int] }

    pub open spec fn same(self, other: Self) -> Event {
        Event::Return(Data::Atom(Atom::Bool(self.index == other.index)))
    }
}

pub open spec fn callable_objects(objects: Functions, ctx: Context) -> bool {
    forall |i: int| 0 <= i < objects.len() ==> #[trigger] objects[i].accepts(ctx, Shape::Atom)
}

pub open spec fn references(base: nat, count: nat) -> Seq<Data> {
    Seq::new(count, |i: int| Data::Atom(Atom::Function(FunctionId { index: (base + i) as nat })))
}

pub open spec fn create(objects: Functions, env: Env, views: Seq<Projection>, next: Dest) -> Effect {
    let created = Seq::new(views.len(), |i: int| views[i].close(env));
    let refs = tuple(references(objects.len(), views.len()), 0);
    Effect { created, ..jump(next.close(env), refs) }
}

pub open spec fn publish(objects: Functions, v: Data, slots: Seq<nat>) -> Effect {
    if forall |i: int| 0 <= i < slots.len() ==>
        (v.lookup(#[trigger] slots[i]) matches Data::Atom(Atom::Function(f)) && f.live(objects)) {
        let ids = Seq::new(slots.len(), |i: int| v.lookup(slots[i])->Atom_0->Function_0);
        Effect { event: Event::Publish(ids), ..idle() }
    } else { raise(Data::Atom(Atom::TypeError), None) }
}

pub proof fn creation(s: State, env: Env, views: Seq<Projection>, next: Dest, v: Data)
    requires s.ready.len() > 0,
        forall |i: int| 0 <= i < views.len() ==> #[trigger] views[i].scoped(env.len())
    ensures ({
        let e = Action::Create(views, next).effect(env, s.heap, v, s.issued, s.store, s.functions);
        let t = commit(s, e);
        let base = s.functions.len();
        &&& t.functions.len() == base + views.len() && extends(s.functions, t.functions)
        &&& t.published == s.published
        &&& forall |i: int| 0 <= i < views.len() ==> {
            let f = FunctionId { index: (base + i) as nat };
            &&& !f.live(s.functions) && f.live(t.functions)
            &&& f.entry(t.functions) == #[trigger] views[i].close(env)
            &&& t.ready[0].arg.lookup(i as nat) == Data::Atom(Atom::Function(f))
        }
    })
{
    let base = s.functions.len();
    let t = commit(s, create(s.functions, env, views, next));
    assert forall |i: int| 0 <= i < views.len() implies
        t.functions[base + i] == #[trigger] views[i].close(env)
        && t.ready[0].arg.lookup(i as nat) == references(base, views.len())[i] by {
        position(references(base, views.len()), 0, i);
    }
}

pub proof fn publication(s: State, env: Env, v: Data, slots: Seq<nat>, ids: Seq<FunctionId>)
    requires s.ready.len() > 0, ids.len() == slots.len(),
        forall |i: int| #![trigger ids[i]] 0 <= i < slots.len() ==> ids[i].live(s.functions)
            && v.lookup(slots[i]) == Data::Atom(Atom::Function(ids[i]))
    ensures ({
        let e = Action::Publish(slots).effect(env, s.heap, v, s.issued, s.store, s.functions);
        let t = commit(s, e);
        &&& e.event == Event::Publish(ids)
        &&& t.functions == s.functions && t.published == s.published.union(ids.to_set())
    })
{
    assert forall |i: int| 0 <= i < slots.len() implies
        (v.lookup(#[trigger] slots[i]) matches Data::Atom(Atom::Function(f)) && f.live(s.functions)) by {
        assert(ids[i].live(s.functions));
    }
    assert(publish(s.functions, v, slots).event->Publish_0 =~= ids);
}

pub proof fn identity(s: State, a: FunctionId, b: FunctionId, arg: Data)
    requires a.live(s.functions), b.live(s.functions)
    ensures ({
        let f = Box::new(Data::Atom(Atom::Function(a)));
        let pair = Data::Field(0, f, Box::new(Data::Atom(Atom::Function(b))));
        let call = Data::Field(0, f, Box::new(arg));
        &&& Action::Same.effect(Seq::empty(), s.heap, pair, s.issued, s.store, s.functions).event
            == Event::Return(Data::Atom(Atom::Bool(a == b)))
        &&& Action::Invoke.effect(Seq::empty(), s.heap, call, s.issued, s.store, s.functions)
            == jump(a.entry(s.functions), arg)
    })
{}

}
