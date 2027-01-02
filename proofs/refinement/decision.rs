use crate::data::Relation;
use crate::known::{compare, compared, truth, truthy};
use crate::records::Leaf;
use crate::trace::{Inputs, Unknown};
use vstd::prelude::*;

verus! {

pub open spec fn update(inputs: Inputs, i: int, x: Unknown) -> Inputs {
    |j: int| if j == i { x } else { inputs(j) }
}

// In the generic case every opaque value stands only for itself.
pub open spec fn generic(inputs: Inputs) -> bool {
    forall|i: usize| (#[trigger] inputs(i as int)).token == Some(i)
}

// Inputs are tested in ascending order and every test matters, so two
// trees denote the same function only if they are equal.
pub enum Tree {
    Leaf(Leaf),
    Test(usize, Box<Tree>, Box<Tree>),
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
    pub open spec fn reduced(self, low: int, bound: int) -> bool
        decreases self
    {
        match self {
            Self::Leaf(Leaf::Input(i)) => i < bound,
            Self::Leaf(_) => true,
            Self::Test(i, yes, no) => low <= i < bound && yes != no
                && yes.reduced(i + 1, bound) && no.reduced(i + 1, bound),
        }
    }

    pub proof fn raise(self, low: int, bound: int, high: int)
        requires self.reduced(low, bound), bound <= high
        ensures self.reduced(low, high)
        decreases self
    {
        if let Self::Test(i, yes, no) = self {
            yes.raise(i + 1, bound, high);
            no.raise(i + 1, bound, high);
        }
    }

    // A later input changes nothing.
    pub proof fn stable(self, low: int, bound: int, inputs: Inputs, x: Unknown)
        requires self.reduced(low, bound)
        ensures self.eval(update(inputs, bound, x)) == self.eval(inputs)
        decreases self
    {
        if let Self::Test(i, yes, no) = self {
            yes.stable(i + 1, bound, inputs, x);
            no.stable(i + 1, bound, inputs, x);
        }
    }

    // No opaque value decides a test.
    pub open spec fn decided(self) -> bool
        decreases self
    {
        match self {
            Self::Leaf(leaf) => !(leaf is Input),
            Self::Test(_, yes, no) => yes.decided() && no.decided(),
        }
    }

    pub open spec fn binary(self) -> bool
        decreases self
    {
        match self {
            Self::Leaf(leaf) => leaf is Bit,
            Self::Test(_, yes, no) => yes.binary() && no.binary(),
        }
    }

    // A condition other than `false` holds for some input.
    pub proof fn satisfiable(self, bound: int)
        requires self.reduced(0, bound), self.binary(), self != Self::Leaf(Leaf::Bit(false))
        ensures exists|inputs: Inputs| generic(inputs) && #[trigger] self.eval(inputs) == Leaf::Bit(true)
    {
        let never = Self::Leaf(Leaf::Bit(false));
        if forall|inputs: Inputs| generic(inputs)
            ==> #[trigger] self.eval(inputs) == never.eval(inputs) {
            self.unique(never, 0, bound);
        }
        let inputs = choose|inputs: Inputs| generic(inputs)
            && #[trigger] self.eval(inputs) != never.eval(inputs);
        self.two_valued(inputs);
    }

    pub proof fn two_valued(self, inputs: Inputs)
        requires self.binary()
        ensures self.decided(), self.eval(inputs) is Bit
        decreases self
    {
        if let Self::Test(_, yes, no) = self {
            yes.two_valued(inputs);
            no.two_valued(inputs);
        }
    }

    spec fn given(self, i: int, answer: bool) -> Tree {
        match self {
            Self::Test(j, yes, no) if i == j => if answer { *yes } else { *no },
            _ => self,
        }
    }

    spec fn first(self) -> int {
        match self { Self::Leaf(_) => usize::MAX as int, Self::Test(i, _, _) => i as int }
    }

    proof fn independent(self, low: int, bound: int, inputs: Inputs, i: int, x: Unknown)
        requires self.reduced(low, bound), i < low, x.token == inputs(i).token
        ensures self.eval(update(inputs, i, x)) == self.eval(inputs)
        decreases self
    {
        if let Self::Test(j, yes, no) = self {
            yes.independent(j + 1, bound, inputs, i, x);
            no.independent(j + 1, bound, inputs, i, x);
        }
    }

    pub proof fn unique(self, other: Tree, low: int, bound: int)
        requires
            0 <= low, self.reduced(low, bound), other.reduced(low, bound),
            forall|inputs: Inputs| generic(inputs)
                ==> #[trigger] self.eval(inputs) == other.eval(inputs),
        ensures self == other
        decreases self, other
    {
        if self is Leaf && other is Leaf {
            let inputs = |i: int| Unknown { bit: false, token: Some(i as usize) };
            assert(self.eval(inputs) == other.eval(inputs));
        } else {
            let i = if self.first() < other.first() { self.first() } else { other.first() };
            assert forall|answer: bool| #[trigger] self.given(i, answer) == other.given(i, answer) by {
                let (a, b) = (self.given(i, answer), other.given(i, answer));
                assert forall|inputs: Inputs| generic(inputs)
                    implies #[trigger] a.eval(inputs) == b.eval(inputs) by {
                    let x = Unknown { bit: answer, token: inputs(i).token };
                    let fixed = update(inputs, i, x);
                    a.independent(i + 1, bound, inputs, i, x);
                    b.independent(i + 1, bound, inputs, i, x);
                    assert(self.eval(fixed) == other.eval(fixed));
                }
                a.unique(b, i + 1, bound);
            }
            assert(self.given(i, true) == other.given(i, true));
            assert(self.given(i, false) == other.given(i, false));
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
        decreases self
    {
        match self {
            Self::Leaf(leaf) => Self::Leaf(*leaf),
            Self::Test(i, yes, no) => Self::Test(*i, Box::new(yes.copy()), Box::new(no.copy())),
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
        ensures i == self.first()
    {
        match self { Self::Leaf(_) => usize::MAX, Self::Test(i, _, _) => *i }
    }

    pub fn choose(test: &Tree, a: &Tree, b: &Tree, Ghost(low): Ghost<int>, Ghost(bound): Ghost<int>)
        -> (tree: Tree)
        requires
            0 <= low, bound <= usize::MAX, test.decided(),
            test.reduced(low, bound), a.reduced(low, bound), b.reduced(low, bound),
        ensures
            tree.reduced(low, bound), a.decided() && b.decided() ==> tree.decided(),
            a.binary() && b.binary() ==> tree.binary(),
            forall|inputs: Inputs| #[trigger] tree.eval(inputs)
                == if test.eval(inputs) == Leaf::Bit(true) { a.eval(inputs) } else { b.eval(inputs) },
        decreases test, a, b
    {
        if let Tree::Leaf(leaf) = test {
            return if matches!(leaf, Leaf::Bit(true)) { a.copy() } else { b.copy() };
        }
        let i = test.top().min(a.top()).min(b.top());
        let yes = Self::choose(test.assume_answer(i, true), a.assume_answer(i, true),
            b.assume_answer(i, true), Ghost(i + 1), Ghost(bound));
        let no = Self::choose(test.assume_answer(i, false), a.assume_answer(i, false),
            b.assume_answer(i, false), Ghost(i + 1), Ghost(bound));
        Self::test(i, yes, no)
    }

    fn test(i: usize, yes: Tree, no: Tree) -> (tree: Tree)
        ensures
            tree == if yes == no { yes } else { Self::Test(i, Box::new(yes), Box::new(no)) },
            forall|inputs: Inputs| #[trigger] tree.eval(inputs)
                == if inputs(i as int).bit { yes.eval(inputs) } else { no.eval(inputs) },
    {
        if yes.same(&no) { yes } else { Self::Test(i, Box::new(yes), Box::new(no)) }
    }
}

// A Boolean that some inputs leave open. `holds` is false for them.
pub struct Partial {
    pub known: Tree,
    pub holds: Tree,
}

impl Partial {
    pub open spec fn reduced(self, low: int, bound: int) -> bool {
        &&& self.known.reduced(low, bound) && self.known.binary()
        &&& self.holds.reduced(low, bound) && self.holds.binary()
    }

    pub fn constant(value: Option<bool>) -> (out: Self)
        ensures
            forall|low: int, bound: int| out.reduced(low, bound),
            forall|inputs: Inputs| #[trigger] out.known.eval(inputs) == Leaf::Bit(value is Some),
            forall|inputs: Inputs| #[trigger] out.holds.eval(inputs) == Leaf::Bit(value == Some(true)),
    {
        Self {
            known: Tree::Leaf(Leaf::Bit(value.is_some())),
            holds: Tree::Leaf(Leaf::Bit(matches!(value, Some(true)))),
        }
    }

    fn test(i: usize, yes: Self, no: Self, Ghost(bound): Ghost<int>) -> (out: Self)
        requires i < bound, yes.reduced(i + 1, bound), no.reduced(i + 1, bound)
        ensures
            forall|low: int| low <= i ==> out.reduced(low, bound),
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

    pub fn compare(
        relation: Relation, a: &Tree, b: &Tree, Ghost(low): Ghost<int>, Ghost(bound): Ghost<int>,
    ) -> (out: Self)
        requires 0 <= low, bound <= usize::MAX, a.reduced(low, bound), b.reduced(low, bound)
        ensures
            out.reduced(low, bound),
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
        let yes = Self::compare(relation, a.assume_answer(i, true), b.assume_answer(i, true),
            Ghost(i + 1), Ghost(bound));
        let no = Self::compare(relation, a.assume_answer(i, false), b.assume_answer(i, false),
            Ghost(i + 1), Ghost(bound));
        Self::test(i, yes, no, Ghost(bound))
    }

    pub fn truth(tree: &Tree, Ghost(low): Ghost<int>, Ghost(bound): Ghost<int>) -> (out: Self)
        requires 0 <= low, bound <= usize::MAX, tree.reduced(low, bound)
        ensures
            out.reduced(low, bound),
            forall|inputs: Inputs| #[trigger] out.known.eval(inputs)
                == Leaf::Bit(truth(tree.eval(inputs)) is Some),
            forall|inputs: Inputs| #[trigger] out.holds.eval(inputs)
                == Leaf::Bit(truth(tree.eval(inputs)) == Some(true)),
        decreases tree
    {
        match tree {
            Tree::Leaf(x) => Self::constant(truthy(*x)),
            Tree::Test(i, yes, no) => {
                let yes = Self::truth(yes, Ghost(i + 1), Ghost(bound));
                let no = Self::truth(no, Ghost(i + 1), Ghost(bound));
                Self::test(*i, yes, no, Ghost(bound))
            },
        }
    }
}

}
