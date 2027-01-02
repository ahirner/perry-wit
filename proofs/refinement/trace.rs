use crate::records::{Data, Leaf, Row, Ty, load, read, typed};
use crate::structure::{Value, projection};
use vstd::prelude::*;

verus! {

// A node names earlier results by ordinal. Both arms are terms. Only the
// selected value reaches a join in this pure, total fragment.
pub enum Event {
    Argument(usize),
    Literal(bool),
    Allocate(Row),
    Project(usize, usize),
    Join(usize, usize, usize),
}

impl Event {
    pub fn same(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other)
    {
        match (self, other) {
            (Self::Argument(i), Self::Argument(j)) => *i == *j,
            (Self::Literal(x), Self::Literal(y)) => *x == *y,
            (Self::Allocate(x), Self::Allocate(y)) => x.same(y),
            (Self::Project(x, k), Self::Project(y, l)) => *x == *y && *k == *l,
            (Self::Join(c, x, y), Self::Join(d, u, v)) =>
                *c == *d && *x == *u && *y == *v,
            _ => false,
        }
    }

    pub open spec fn infer(self, env: Seq<Ty>, arity: usize) -> Option<Ty> {
        match self {
            Self::Argument(i) => if i < arity { Some(Ty::Bit) } else { None },
            Self::Literal(_) => Some(Ty::Bit),
            Self::Allocate(r) => r.infer(env),
            Self::Project(i, k) => if i < env.len() { env[i as int].find(k) } else { None },
            Self::Join(c, a, b) => if c < env.len() && a < env.len() && b < env.len()
                && env[c as int] == Ty::Bit && env[a as int] == env[b as int] {
                Some(env[a as int])
            } else { None },
        }
    }

    fn check(&self, env: &Vec<Ty>, arity: usize) -> (t: Option<Ty>)
        ensures t == self.infer(env@, arity)
    {
        match self {
            Self::Argument(i) => if *i < arity { Some(Ty::Bit) } else { None },
            Self::Literal(_) => Some(Ty::Bit),
            Self::Allocate(r) => r.check(env),
            Self::Project(i, k) => if *i < env.len() { env[*i].member(*k) } else { None },
            Self::Join(c, a, b) => if *c < env.len() && *a < env.len() && *b < env.len()
                && matches!(env[*c], Ty::Bit) && env[*a].same(&env[*b]) {
                Some(env[*a].copy())
            } else { None },
        }
    }

    pub open spec fn eval(self, env: Seq<Data>, input: Seq<bool>, slots: bool) -> Data {
        match self {
            Self::Argument(i) => Value::Atom(Leaf::Bit(input[i as int])),
            Self::Literal(b) => Value::Atom(Leaf::Bit(b)),
            Self::Allocate(r) => r.make(env),
            Self::Project(i, k) => {
                let v = env[i as int];
                if slots { load(v, v.shape().index(k as nat)) } else { read(v, k as nat) }
            },
            Self::Join(c, a, b) => if env[c as int] == Value::Atom(Leaf::Bit(true)) {
                env[a as int]
            } else { env[b as int] },
        }
    }

    proof fn preserve(self, env: Seq<Data>, types: Seq<Ty>, input: Seq<bool>, arity: usize)
        requires
            input.len() == arity,
            typed(env, types),
            self.infer(types, arity) is Some,
        ensures
            self.eval(env, input, false) == self.eval(env, input, true),
            self.eval(env, input, false).shape() == self.infer(types, arity).unwrap().shape()
    {
        match self {
            Self::Allocate(r) => r.allocation(env, types),
            Self::Project(i, k) => {
                assert(env[i as int].shape() == types[i as int].shape());
                types[i as int].lookup(k);
                projection(env[i as int], k as nat);
                types[i as int].find(k).unwrap().content(env[i as int].lookup(k as nat));
            },
            Self::Join(c, a, b) => {
                assert(env[c as int].shape() == types[c as int].shape());
                assert(env[a as int].shape() == types[a as int].shape());
                assert(env[b as int].shape() == types[b as int].shape());
            },
            _ => (),
        }
    }
}

pub open spec fn signature(code: Seq<Event>, arity: usize) -> Option<Seq<Ty>>
    decreases code.len()
{
    if code.len() == 0 { Some(Seq::empty()) }
    else {
        match signature(code.drop_last(), arity) {
            Some(env) => match code.last().infer(env, arity) {
                Some(t) => Some(env.push(t)),
                None => None,
            },
            None => None,
        }
    }
}

pub fn check(code: &Vec<Event>, arity: usize) -> (ts: Option<Vec<Ty>>)
    ensures match ts {
        Some(types) => signature(code@, arity) == Some(types@) && types.len() == code.len(),
        None => signature(code@, arity) is None,
    }
{
    let mut types = Vec::new();
    let mut i = 0;
    while i < code.len()
        invariant
            i <= code.len(),
            types.len() == i,
            signature(code@.take(i as int), arity) == Some(types@),
        decreases code.len() - i
    {
        assert(code@.take(i + 1).drop_last() =~= code@.take(i as int));
        assert(code@.take(i + 1).last() == code@[i as int]);
        match code[i].check(&types, arity) {
            Some(ty) => types.push(ty),
            None => {
                proof { ill_typed(code@, arity, i + 1); }
                return None;
            },
        }
        i += 1;
    }
    assert(code@.take(i as int) =~= code@);
    Some(types)
}

pub proof fn ill_typed(code: Seq<Event>, arity: usize, n: int)
    requires 0 <= n <= code.len(), signature(code.take(n), arity) is None
    ensures signature(code, arity) is None
    decreases code.len() - n
{
    if n < code.len() {
        assert(code.drop_last().take(n) =~= code.take(n));
        ill_typed(code.drop_last(), arity, n);
    } else {
        assert(code.take(n) =~= code);
    }
}

pub open spec fn evaluate(code: Seq<Event>, input: Seq<bool>, slots: bool) -> Seq<Data>
    decreases code.len()
{
    if code.len() == 0 { Seq::empty() }
    else {
        let env = evaluate(code.drop_last(), input, slots);
        env.push(code.last().eval(env, input, slots))
    }
}

pub proof fn preservation(code: Seq<Event>, input: Seq<bool>, arity: usize)
    requires
        input.len() == arity,
        signature(code, arity) is Some,
    ensures
        typed(evaluate(code, input, false), signature(code, arity).unwrap()),
        evaluate(code, input, false).len() == code.len(),
        evaluate(code, input, false) == evaluate(code, input, true),
    decreases code.len()
{
    if code.len() != 0 {
        let prefix = code.drop_last();
        preservation(prefix, input, arity);
        let env = evaluate(prefix, input, false);
        let types = signature(prefix, arity).unwrap();
        code.last().preserve(env, types, input, arity);
        let values = evaluate(code, input, false);
        assert forall|i: int| 0 <= i < values.len()
            implies #[trigger] values[i].shape() == signature(code, arity).unwrap()[i].shape()
        by {
            if i < env.len() {
                assert(env[i].shape() == types[i].shape());
            }
        }
    }
}

}
