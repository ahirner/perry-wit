use crate::data::{Slot, Sort};
use crate::env::resolve;
use crate::layout::{rank, slots};
use crate::records::{Data, Field, Leaf, Row, property};
use crate::source::fields;
use crate::structure::Value;
use vstd::prelude::*;

verus! {

impl Row {
    pub open spec fn ordered(self, low: int) -> bool
        decreases self
    {
        match self {
            Self::End => true,
            Self::Cons(g, r) => low < g.name && r.ordered(g.name as int),
        }
    }

    pub(crate) proof fn absent(self, low: int, key: usize, env: Seq<Data>)
        requires self.ordered(low), key <= low
        ensures self.make(env).lookup(key as nat) == Value::<_>::End
        decreases self
    {
        if let Self::Cons(g, r) = self { r.absent(g.name as int, key, env); }
    }

    pub(crate) proof fn inserted(self, low: int, f: Field, key: usize, env: Seq<Data>)
        requires self.ordered(low), f.name > low, self.insert(f) is Some
        ensures
            self.insert(f).unwrap().ordered(low),
            self.make(env).lookup(f.name as nat) == Value::<_>::End,
            self.insert(f).unwrap().make(env).lookup(key as nat) ==
                if key == f.name { property(Leaf::Rank(f.rank), env[f.value as int]) }
                else { self.make(env).lookup(key as nat) },
        decreases self
    {
        reveal_with_fuel(Row::ordered, 2);
        if let Self::Cons(g, r) = self {
            if f.name < g.name { r.absent(g.name as int, f.name, env); }
            else { r.inserted(g.name as int, f, key, env); }
        }
    }
}

pub(crate) proof fn initializer(names: Seq<usize>, stack: Seq<usize>, base: int, i: int, env: Seq<Data>)
    requires names.len() <= usize::MAX, fields(names, stack, base) is Some
    ensures
        fields(names, stack, base).unwrap().ordered(-1),
        0 <= i < names.len() ==> fields(names, stack, base).unwrap().make(env).lookup(names[i] as nat)
            == property(Leaf::Rank(i as usize), env[stack[base + i] as int]),
    decreases names.len()
{
    if names.len() > 0 {
        let k = names.len() - 1;
        initializer(names.drop_last(), stack, base, i, env);
        fields(names.drop_last(), stack, base).unwrap().inserted(-1, Field {
            name: names[k], value: stack[base + k], rank: k as usize,
        }, names[i], env);
        if 0 <= i < k { assert(names.drop_last()[i] == names[i]); }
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
    }
}

pub(crate) proof fn operand(
    scope: Seq<(usize, usize)>, types: Seq<Sort>, layout: Seq<Slot>,
    args: Seq<usize>, order: Seq<usize>, start: int, slot: usize, env: Seq<Data>,
)
    requires
        0 <= start <= layout.len(),
        order.len() <= usize::MAX,
        slots(scope, types, layout, args, order, start) is Some,
    ensures
        slots(scope, types, layout, args, order, start).unwrap().ordered(-1),
        start <= slot < layout.len() ==> {
            &&& rank(order, slot) is Some
            &&& order[rank(order, slot).unwrap() as int] == slot
            &&& resolve(scope, args[slot as int]) is Some
            &&& slots(scope, types, layout, args, order, start).unwrap().make(env)
                .lookup(layout[slot as int].name as nat)
                == property(Leaf::Rank(rank(order, slot).unwrap()),
                    env[resolve(scope, args[slot as int]).unwrap() as int])
        },
    decreases layout.len() - start
{
    if start < layout.len() {
        operand(scope, types, layout, args, order, start + 1, slot, env);
        rank_is_inverse(order, start as usize);
        slots(scope, types, layout, args, order, start + 1).unwrap().inserted(-1, Field {
            name: layout[start].name,
            value: resolve(scope, args[start]).unwrap(),
            rank: rank(order, start as usize).unwrap(),
        }, layout[slot as int].name, env);
    }
}

}
