use crate::records::Leaf;
use vstd::prelude::*;

verus! {

// Inputs are tested in ascending order and every test matters, so two
// trees denote the same function only if they are equal.
pub enum Tree {
    Leaf(Leaf),
    Test(usize, Box<Tree>, Box<Tree>),
}

impl Tree {
    pub open spec fn eval(self, input: Seq<bool>) -> Leaf
        decreases self
    {
        match self {
            Self::Leaf(leaf) => leaf,
            Self::Test(i, yes, no) => if input[i as int] { yes.eval(input) } else { no.eval(input) },
        }
    }

    pub open spec fn reduced(self, low: int, arity: int) -> bool
        decreases self
    {
        match self {
            Self::Leaf(_) => true,
            Self::Test(i, yes, no) => low <= i < arity && yes != no
                && yes.reduced(i + 1, arity) && no.reduced(i + 1, arity),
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

    proof fn independent(self, low: int, arity: int, input: Seq<bool>, i: int, answer: bool)
        requires self.reduced(low, arity), 0 <= i < low, input.len() == arity
        ensures self.eval(input.update(i, answer)) == self.eval(input)
        decreases self
    {
        if let Self::Test(j, yes, no) = self {
            yes.independent(j + 1, arity, input, i, answer);
            no.independent(j + 1, arity, input, i, answer);
        }
    }

    pub proof fn unique(self, other: Tree, low: int, arity: int)
        requires
            0 <= low, 0 <= arity,
            self.reduced(low, arity), other.reduced(low, arity),
            forall|input: Seq<bool>| input.len() == arity
                ==> #[trigger] self.eval(input) == other.eval(input),
        ensures self == other
        decreases self, other
    {
        if self is Leaf && other is Leaf {
            let input = Seq::new(arity as nat, |i: int| false);
            assert(self.eval(input) == other.eval(input));
        } else {
            let i = if self.first() < other.first() { self.first() } else { other.first() };
            assert forall|answer: bool| #[trigger] self.given(i, answer) == other.given(i, answer) by {
                let (a, b) = (self.given(i, answer), other.given(i, answer));
                assert forall|input: Seq<bool>| input.len() == arity
                    implies #[trigger] a.eval(input) == b.eval(input) by {
                    let fixed = input.update(i, answer);
                    a.independent(i + 1, arity, input, i, answer);
                    b.independent(i + 1, arity, input, i, answer);
                    assert(self.eval(fixed) == other.eval(fixed));
                }
                a.unique(b, i + 1, arity);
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
            (Self::Leaf(Leaf::Rank(x)), Self::Leaf(Leaf::Rank(y))) => *x == *y,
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

    pub fn choose(test: &Tree, a: &Tree, b: &Tree, Ghost(low): Ghost<int>, Ghost(arity): Ghost<int>)
        -> (tree: Tree)
        requires
            0 <= low, arity <= usize::MAX,
            test.reduced(low, arity), a.reduced(low, arity), b.reduced(low, arity),
        ensures
            tree.reduced(low, arity),
            forall|input: Seq<bool>| input.len() == arity ==> #[trigger] tree.eval(input)
                == if test.eval(input) == Leaf::Bit(true) { a.eval(input) } else { b.eval(input) },
        decreases test, a, b
    {
        if let Tree::Leaf(leaf) = test {
            return if matches!(leaf, Leaf::Bit(true)) { a.copy() } else { b.copy() };
        }
        let i = test.top().min(a.top()).min(b.top());
        let yes = Self::choose(test.assume_answer(i, true), a.assume_answer(i, true),
            b.assume_answer(i, true), Ghost(i + 1), Ghost(arity));
        let no = Self::choose(test.assume_answer(i, false), a.assume_answer(i, false),
            b.assume_answer(i, false), Ghost(i + 1), Ghost(arity));
        if yes.same(&no) { yes } else { Tree::Test(i, Box::new(yes), Box::new(no)) }
    }
}

}
