use crate::data::Relation;
use crate::known::{compare, compared, truth, truthy};
use crate::records::Leaf;
use crate::trace::{Inputs, Unknown};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

pub open spec fn update(inputs: Inputs, i: int, x: Unknown) -> Inputs {
    |j: int| if j == i { x } else { inputs(j) }
}

// Inputs are tested in ascending order and redundant tests are omitted, so programs that
// agree usually have equal trees. No proof relies on it, because a mismatch only rejects.
pub enum Tree {
    Leaf(Leaf),
    Test(usize, Rc<Tree>, Rc<Tree>),
}

impl Tree {
    pub open spec fn eval(self, inputs: Inputs) -> Leaf
        decreases self
    {
        match self {
            Self::Leaf(Leaf::Input(i)) => inputs(i as int).value(),
            Self::Leaf(leaf) => leaf,
            Self::Test(i, yes, no) =>
                if inputs(i as int).bit { yes.eval(inputs) } else { no.eval(inputs) },
        }
    }

    // `bound` counts the inputs that are known so far.
    pub open spec fn bounded(self, bound: int) -> bool
        decreases self
    {
        match self {
            Self::Leaf(Leaf::Input(i)) => i < bound,
            Self::Leaf(_) => true,
            Self::Test(i, yes, no) => i < bound && yes.bounded(bound) && no.bounded(bound),
        }
    }

    pub proof fn raise(&self, bound: int, high: int)
        requires self.bounded(bound), bound <= high
        ensures self.bounded(high)
        decreases self
    {
        if let Self::Test(_, yes, no) = self {
            yes.raise(bound, high);
            no.raise(bound, high);
        }
    }

    // A later input changes nothing.
    pub proof fn stable(&self, bound: int, inputs: Inputs, x: Unknown)
        requires self.bounded(bound)
        ensures self.eval(update(inputs, bound, x)) == self.eval(inputs)
        decreases self
    {
        if let Self::Test(_, yes, no) = self {
            yes.stable(bound, inputs, x);
            no.stable(bound, inputs, x);
        }
    }

    spec fn given(self, i: int, answer: bool) -> Tree {
        match self {
            Self::Test(j, yes, no) if i == j => if answer { *yes } else { *no },
            _ => self,
        }
    }

    pub fn same(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other)
        decreases self
    {
        match (self, other) {
            (Self::Leaf(Leaf::Bit(x)), Self::Leaf(Leaf::Bit(y))) => *x == *y,
            (Self::Leaf(Leaf::Number(x)), Self::Leaf(Leaf::Number(y))) => *x == *y,
            (Self::Leaf(Leaf::Nothing), Self::Leaf(Leaf::Nothing)) => true,
            (Self::Leaf(Leaf::Rank(x)), Self::Leaf(Leaf::Rank(y)))
            | (Self::Leaf(Leaf::Constant(x)), Self::Leaf(Leaf::Constant(y)))
            | (Self::Leaf(Leaf::Input(x)), Self::Leaf(Leaf::Input(y))) => *x == *y,
            (Self::Test(i, a, b), Self::Test(j, c, d)) => *i == *j && a.same(c) && b.same(d),
            _ => false,
        }
    }

    pub fn copy(&self) -> (tree: Self)
        ensures tree == *self
    {
        match self {
            Self::Leaf(leaf) => Self::Leaf(*leaf),
            Self::Test(i, yes, no) => Self::Test(*i, yes.clone(), no.clone()),
        }
    }

    fn assume_answer(&self, i: usize, answer: bool) -> (tree: &Self)
        ensures *tree == self.given(i as int, answer)
    {
        match self {
            Self::Test(j, yes, no) if *j == i => if answer { yes } else { no },
            _ => self,
        }
    }

    fn top(&self) -> (i: usize)
        ensures i == match self { Self::Leaf(_) => usize::MAX, Self::Test(i, _, _) => *i }
    {
        match self { Self::Leaf(_) => usize::MAX, Self::Test(i, _, _) => *i }
    }

    pub fn choose(test: &Tree, a: &Tree, b: &Tree, Ghost(bound): Ghost<int>) -> (tree: Tree)
        requires bound <= usize::MAX, test.bounded(bound), a.bounded(bound), b.bounded(bound)
        ensures
            tree.bounded(bound),
            forall|inputs: Inputs| #[trigger] tree.eval(inputs)
                == if test.eval(inputs) == Leaf::Bit(true) { a.eval(inputs) } else { b.eval(inputs) },
        decreases test, a, b
    {
        if let Tree::Leaf(leaf) = test {
            return if matches!(leaf, Leaf::Bit(true)) { a.copy() } else { b.copy() };
        }
        let i = test.top().min(a.top()).min(b.top());
        let yes = Self::choose(test.assume_answer(i, true), a.assume_answer(i, true),
            b.assume_answer(i, true), Ghost(bound));
        let no = Self::choose(test.assume_answer(i, false), a.assume_answer(i, false),
            b.assume_answer(i, false), Ghost(bound));
        Self::test(i, yes, no)
    }

    fn test(i: usize, yes: Tree, no: Tree) -> (tree: Tree)
        ensures
            tree == if yes == no { yes } else { Self::Test(i, Rc::new(yes), Rc::new(no)) },
            forall|inputs: Inputs| #[trigger] tree.eval(inputs)
                == if inputs(i as int).bit { yes.eval(inputs) } else { no.eval(inputs) },
    {
        if yes.same(&no) { yes } else { Self::Test(i, Rc::new(yes), Rc::new(no)) }
    }
}

// A Boolean that some inputs leave open. `holds` is false for them.
pub struct Partial {
    pub known: Tree,
    pub holds: Tree,
}

impl Partial {
    pub open spec fn bounded(self, bound: int) -> bool {
        self.known.bounded(bound) && self.holds.bounded(bound)
    }

    pub fn constant(value: Option<bool>) -> (out: Self)
        ensures
            forall|bound: int| out.bounded(bound),
            forall|inputs: Inputs| #[trigger] out.known.eval(inputs) == Leaf::Bit(value is Some),
            forall|inputs: Inputs| #[trigger] out.holds.eval(inputs) == Leaf::Bit(value == Some(true)),
    {
        Self {
            known: Tree::Leaf(Leaf::Bit(value.is_some())),
            holds: Tree::Leaf(Leaf::Bit(matches!(value, Some(true)))),
        }
    }

    fn test(i: usize, yes: Self, no: Self) -> (out: Self)
        ensures
            forall|bound: int| i < bound && yes.bounded(bound) && no.bounded(bound) ==> out.bounded(bound),
            forall|inputs: Inputs| #[trigger] out.known.eval(inputs)
                == if inputs(i as int).bit { yes.known.eval(inputs) } else { no.known.eval(inputs) },
            forall|inputs: Inputs| #[trigger] out.holds.eval(inputs)
                == if inputs(i as int).bit { yes.holds.eval(inputs) } else { no.holds.eval(inputs) },
    {
        Self {
            known: Tree::test(i, yes.known, no.known),
            holds: Tree::test(i, yes.holds, no.holds),
        }
    }

    pub fn compare(relation: Relation, a: &Tree, b: &Tree, Ghost(bound): Ghost<int>) -> (out: Self)
        requires bound <= usize::MAX, a.bounded(bound), b.bounded(bound)
        ensures
            out.bounded(bound),
            forall|inputs: Inputs| #[trigger] out.known.eval(inputs)
                == Leaf::Bit(compare(relation, a.eval(inputs), b.eval(inputs)) is Some),
            forall|inputs: Inputs| #[trigger] out.holds.eval(inputs)
                == Leaf::Bit(compare(relation, a.eval(inputs), b.eval(inputs)) == Some(true)),
        decreases a, b
    {
        if let (Tree::Leaf(x), Tree::Leaf(y)) = (a, b) {
            return Self::constant(compared(relation, *x, *y));
        }
        let i = a.top().min(b.top());
        let yes = Self::compare(relation, a.assume_answer(i, true), b.assume_answer(i, true), Ghost(bound));
        let no = Self::compare(relation, a.assume_answer(i, false), b.assume_answer(i, false), Ghost(bound));
        Self::test(i, yes, no)
    }

    pub fn truth(tree: &Tree, Ghost(bound): Ghost<int>) -> (out: Self)
        requires tree.bounded(bound)
        ensures
            out.bounded(bound),
            forall|inputs: Inputs| #[trigger] out.known.eval(inputs)
                == Leaf::Bit(truth(tree.eval(inputs)) is Some),
            forall|inputs: Inputs| #[trigger] out.holds.eval(inputs)
                == Leaf::Bit(truth(tree.eval(inputs)) == Some(true)),
        decreases tree
    {
        match tree {
            Tree::Leaf(x) => Self::constant(truthy(*x)),
            Tree::Test(i, yes, no) =>
                Self::test(*i, Self::truth(yes, Ghost(bound)), Self::truth(no, Ghost(bound))),
        }
    }
}

}
