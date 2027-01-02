use crate::data::{Slot, Sort};
use crate::env::resolve;
use crate::layout::{rank, slots};
use crate::records::{Field, Row};
use crate::source::fields;
use crate::structure::{Value, projection};
use vstd::prelude::*;

verus! {

impl Row {
    pub open spec fn named(self, key: usize) -> Option<Field>
        decreases self
    {
        match self {
            Self::End => None,
            Self::Cons(g, r) => if g.name == key { Some(g) } else { r.named(key) },
        }
    }

    pub open spec fn ordered(self, low: int) -> bool
        decreases self
    {
        match self {
            Self::End => true,
            Self::Cons(g, r) => low < g.name && r.ordered(g.name as int),
        }
    }

    proof fn absent(self, low: int, key: usize)
        requires self.ordered(low), key <= low
        ensures self.named(key) is None
        decreases self
    {
        if let Self::Cons(g, r) = self { r.absent(g.name as int, key); }
    }

    proof fn inserted(self, low: int, f: Field, key: usize)
        requires self.ordered(low), f.name > low, self.insert(f) is Some
        ensures
            self.insert(f).unwrap().ordered(low),
            self.named(f.name) is None,
            self.insert(f).unwrap().named(key) ==
                if key == f.name { Some(f) } else { self.named(key) },
        decreases self
    {
        reveal_with_fuel(Row::ordered, 2);
        if let Self::Cons(g, r) = self {
            if f.name < g.name {
                r.absent(g.name as int, f.name);
            } else {
                r.inserted(g.name as int, f, key);
            }
        }
    }

    proof fn read(self, key: usize, env: Seq<Value<bool>>)
        requires self.named(key) is Some
        ensures self.make(env).lookup(key as nat) == env[self.named(key).unwrap().value as int]
        decreases self
    {
        if let Self::Cons(g, r) = self {
            if key != g.name { r.read(key, env); }
        }
    }
}

proof fn source_field(names: Seq<usize>, stack: Seq<usize>, base: int, i: int)
    requires
        names.len() <= usize::MAX,
        fields(names, stack, base) is Some,
    ensures
        fields(names, stack, base).unwrap().ordered(-1),
        0 <= i < names.len() ==> fields(names, stack, base).unwrap().named(names[i])
            == Some(Field { name: names[i], value: stack[base + i], rank: i as usize }),
    decreases names.len()
{
    if names.len() > 0 {
        source_field(names.drop_last(), stack, base, i);
        let prefix = fields(names.drop_last(), stack, base).unwrap();
        let k = names.len() - 1;
        prefix.inserted(-1, Field {
            name: names[k], value: stack[base + k], rank: k as usize,
        }, names[i]);
        if 0 <= i < k {
            assert(names.drop_last()[i] == names[i]);
        }
    }
}

proof fn rank_is_inverse(order: Seq<usize>, slot: usize)
    requires order.len() <= usize::MAX, rank(order, slot) is Some
    ensures
        rank(order, slot).unwrap() < order.len(),
        order[rank(order, slot).unwrap() as int] == slot,
    decreases order.len()
{
    if order.len() > 0 && order.last() != slot {
        rank_is_inverse(order.drop_last(), slot);
        let i = rank(order, slot).unwrap() as int;
        assert(order.drop_last()[i] == order[i]);
    }
}

proof fn target_field(
    scope: Seq<(usize, usize)>, types: Seq<Sort>, layout: Seq<Slot>,
    args: Seq<usize>, order: Seq<usize>, start: int, f: Field, env: Seq<Value<bool>>,
)
    requires
        start >= 0,
        order.len() <= usize::MAX,
        slots(scope, types, layout, args, order, start) is Some,
        slots(scope, types, layout, args, order, start).unwrap().named(f.name) == Some(f),
    ensures
        start + slots(scope, types, layout, args, order, start).unwrap()
            .make(env).shape().index(f.name as nat) == order[f.rank as int],
        f.rank < order.len(),
        start <= order[f.rank as int] < layout.len() == args.len(),
        layout[order[f.rank as int] as int].name == f.name,
        resolve(scope, args[order[f.rank as int] as int]) == Some(f.value),
        f.value < types.len(),
        types[f.value as int] == layout[order[f.rank as int] as int].ty,
    decreases layout.len() - start
{
    if start < layout.len() {
        if layout[start].name == f.name {
            rank_is_inverse(order, start as usize);
        } else {
            target_field(scope, types, layout, args, order, start + 1, f, env);
        }
    }
}

pub proof fn allocated_field(
    names: Seq<usize>, stack: Seq<usize>, base: int, i: int,
    scope: Seq<(usize, usize)>, types: Seq<Sort>, layout: Seq<Slot>,
    args: Seq<usize>, order: Seq<usize>, env: Seq<Value<bool>>,
)
    requires
        names.len() <= usize::MAX, order.len() <= usize::MAX,
        0 <= i < names.len(), 0 <= base, base + names.len() == stack.len(),
        env.len() == types.len(),
        fields(names, stack, base) is Some,
        fields(names, stack, base) == slots(scope, types, layout, args, order, 0),
    ensures
        i < order.len(),
        order[i] < layout.len() == args.len(),
        layout[order[i] as int].name == names[i],
        resolve(scope, args[order[i] as int]) == Some(stack[base + i]),
        stack[base + i] < env.len(),
        types[stack[base + i] as int] == layout[order[i] as int].ty,
        slots(scope, types, layout, args, order, 0).unwrap().make(env).slot(order[i] as nat)
            == env[stack[base + i] as int],
        fields(names, stack, base).unwrap().make(env).lookup(names[i] as nat)
            == env[stack[base + i] as int],
{
    source_field(names, stack, base, i);
    let r = fields(names, stack, base).unwrap();
    target_field(scope, types, layout, args, order, 0, r.named(names[i]).unwrap(), env);
    r.read(names[i], env);
    projection(r.make(env), names[i] as nat);
}

}
