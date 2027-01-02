use crate::correspondence::initializer;
use crate::records::{Data, Field, Row};
use crate::source::fields;
use crate::structure::{Shape, Value};
use vstd::prelude::*;

verus! {

impl Row {
    pub(super) proof fn typed_insert(self, f: Field, types: Seq<Shape>)
        requires self.infer(types) is Some, f.value < types.len(), self.insert(f) is Some
        ensures self.insert(f) matches Some(r) && r.infer(types) is Some
        decreases self
    {
        if let Self::Cons(g, tail) = self {
            if g.name < f.name { tail.typed_insert(f, types); }
        }
    }

    pub(super) proof fn fresh(self, f: Field, env: Seq<Data>)
        requires self.make(env).lookup(f.name as nat) == Value::<_>::End
        ensures self.insert(f) is Some
        decreases self
    {
        if let Self::Cons(g, tail) = self {
            if g.name < f.name { tail.fresh(f, env); }
        }
    }

    pub(super) proof fn extensional(
        self, other: Row, low: int, source: Seq<Data>, target: Seq<Data>,
    )
        requires
            self.ordered(low), other.ordered(low),
            forall|k: usize| #[trigger] self.make(source).lookup(k as nat)
                == other.make(target).lookup(k as nat),
        ensures self.make(source) == other.make(target)
        decreases self
    {
        if let Self::Cons(f, a) = self {
            assert(self.make(source).lookup(f.name as nat) == other.make(target).lookup(f.name as nat));
            if let Self::Cons(g, b) = other {
                if f.name < g.name { b.absent(g.name as int, f.name, target); }
                if g.name < f.name {
                    a.absent(f.name as int, g.name, source);
                    assert(self.make(source).lookup(g.name as nat) == other.make(target).lookup(g.name as nat));
                }
                assert(f.name == g.name);
                assert forall|k: usize| #[trigger] a.make(source).lookup(k as nat)
                    == b.make(target).lookup(k as nat) by {
                    if k == f.name {
                        a.absent(f.name as int, k, source);
                        b.absent(g.name as int, k, target);
                    } else {
                        assert(self.make(source).lookup(k as nat) == other.make(target).lookup(k as nat));
                    }
                }
                a.extensional(*b, f.name as int, source, target);
            }
        } else if let Self::Cons(g, _) = other {
            assert(self.make(source).lookup(g.name as nat) == other.make(target).lookup(g.name as nat));
        }
    }
}

pub(super) proof fn missing(names: Seq<usize>, stack: Seq<usize>, base: int, env: Seq<Data>, key: usize)
    requires names.len() <= usize::MAX, fields(names, stack, base) is Some, !names.contains(key)
    ensures fields(names, stack, base) matches Some(r) && r.make(env).lookup(key as nat) == Value::<_>::End
    decreases names.len()
{
    if names.len() > 0 {
        let i = names.len() - 1;
        assert(names[i] != key);
        assert(!names.drop_last().contains(key)) by {
            if names.drop_last().contains(key) {
                let j = names.drop_last().index_of(key);
                assert(names[j] == key);
            }
        }
        missing(names.drop_last(), stack, base, env, key);
        initializer(names.drop_last(), stack, base, i, env);
        if let Some(prefix) = fields(names.drop_last(), stack, base) {
            prefix.inserted(-1, Field { name: names[i], value: stack[base + i], rank: i as usize }, key, env);
        }
    }
}

}
