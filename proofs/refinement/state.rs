use crate::data::Operator;
use crate::semantics::*;
use crate::facts::admits;
use crate::terms::*;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants};

// What a program holds at one point, on the paths that reach it.
pub struct State {
    pub live: Term,
    pub history: Term,
    pub values: Vec<Term>,
}

impl State {
    pub open spec fn known(self, g: Terms) -> bool {
        &&& self.live < g.count() && self.history < g.count()
        &&& forall|i: int| 0 <= i < self.values.len() ==> #[trigger] self.values@[i] < g.count()
    }

    pub open spec fn reached(self, g: Terms, c: Context) -> bool {
        g.holds(self.live, c)
    }

    pub open spec fn at(self, g: Terms, c: Context) -> Store {
        Store {
            values: self.values@.map_values(|x: Term| g.value(x, c)),
            history: g.at(self.history, c).calls(),
        }
    }

    pub broadcast proof fn lasts(self, g: Terms, old: Terms)
        requires #[trigger] g.extends(old), #[trigger] self.known(old)
        ensures self.known(g)
    {
    }

    pub broadcast proof fn keeps(self, g: Terms, old: Terms, c: Context)
        requires g.extends(old), self.known(old)
        ensures
            #![trigger g.extends(old), self.at(g, c)]
            #![trigger g.extends(old), self.at(old, c)]
            #![trigger g.extends(old), self.reached(g, c)]
            self.at(g, c) == self.at(old, c), self.reached(g, c) == self.reached(old, c),
    {
        assert(self.at(g, c).values =~= self.at(old, c).values);
    }

    // Only the history can tell two states with the same values apart.
    proof fn alike(self, g: Terms, other: State, old: Terms)
        requires g.extends(old), other.known(old), self.values@ == other.values@
        ensures forall|c: Context| #[trigger] self.at(g, c)
            == (Store { history: g.at(self.history, c).calls(), ..other.at(old, c) })
    {
        assert forall|c: Context| #[trigger] self.at(g, c)
            == (Store { history: g.at(self.history, c).calls(), ..other.at(old, c) }) by {
            assert(self.at(g, c).values =~= other.at(old, c).values);
        }
    }

    // No path reaches this state.
    pub fn nowhere(width: usize) -> (out: Self)
        ensures
            out.values.len() == width,
            forall|g: Terms| g.valid() ==> #[trigger] out.known(g),
            forall|g: Terms, c: Context| g.valid() ==> !#[trigger] out.reached(g, c),
    {
        let mut values = Vec::new();
        for i in 0..width
            invariant values.len() == i, forall|k: int| 0 <= k < i ==> #[trigger] values@[k] == END
        {
            values.push(END);
        }
        Self { live: FALSE, history: START, values }
    }

    pub fn leave(&self, exit: Exit, x: Term) -> (out: Self)
        ensures
            out.live == self.live, out.values.len() == 2,
            forall|g: Terms| g.valid() && self.known(g) && x < g.count() ==> #[trigger] out.known(g),
            forall|g: Terms, c: Context| g.valid() ==> #[trigger] out.at(g, c)
                == leave(exit, g.value(x, c), self.at(g, c).history),
    {
        let thrown = if matches!(exit, Exit::Throw) { TRUE } else { FALSE };
        let out = Self { values: vec![thrown, x], ..*self };
        assert forall|g: Terms, c: Context| g.valid() implies #[trigger] out.at(g, c)
            == leave(exit, g.value(x, c), self.at(g, c).history) by {
            assert(out.at(g, c).values =~= seq![g.value(thrown, c), g.value(x, c)]);
        }
        out
    }

    pub fn push(&mut self, x: Term)
        ensures
            final(self).live == old(self).live, final(self).values.len() == old(self).values.len() + 1,
            forall|g: Terms| x < g.count() && #[trigger] old(self).known(g) ==> final(self).known(g),
            forall|g: Terms, c: Context| #![trigger old(self).at(g, c)] #![trigger final(self).at(g, c)]
                final(self).at(g, c) == old(self).at(g, c).push(g.value(x, c)),
    {
        self.values.push(x);
        assert forall|g: Terms, c: Context| #![trigger old(self).at(g, c)] #![trigger self.at(g, c)]
            self.at(g, c) == old(self).at(g, c).push(g.value(x, c)) by {
            assert(self.at(g, c).values =~= old(self).at(g, c).push(g.value(x, c)).values);
        }
    }

    pub fn pop(&mut self) -> (x: Term)
        requires old(self).values.len() > 0
        ensures
            final(self).live == old(self).live, final(self).values.len() == old(self).values.len() - 1,
            forall|g: Terms| #[trigger] old(self).known(g) ==> final(self).known(g) && x < g.count(),
            forall|g: Terms, c: Context| #[trigger] final(self).reached(g, c) == old(self).reached(g, c),
            forall|g: Terms, c: Context| #![trigger old(self).at(g, c)] #![trigger final(self).at(g, c)]
                final(self).at(g, c) == old(self).at(g, c).pop() && g.value(x, c) == old(self).at(g, c).values.last(),
    {
        let x = self.values.pop().unwrap();
        assert forall|g: Terms, c: Context| #![trigger old(self).at(g, c)] #![trigger self.at(g, c)]
            self.at(g, c) == old(self).at(g, c).pop() by {
            assert(self.at(g, c).values =~= old(self).at(g, c).pop().values);
        }
        x
    }

    pub fn set(&mut self, i: usize, x: Term)
        requires i < old(self).values.len()
        ensures
            final(self).live == old(self).live, final(self).values.len() == old(self).values.len(),
            forall|g: Terms| x < g.count() && #[trigger] old(self).known(g) ==> final(self).known(g),
            forall|g: Terms, c: Context| #![trigger old(self).at(g, c)] #![trigger final(self).at(g, c)]
                final(self).at(g, c) == old(self).at(g, c).set(i as int, g.value(x, c)),
    {
        self.values.set(i, x);
        assert forall|g: Terms, c: Context| #![trigger old(self).at(g, c)] #![trigger self.at(g, c)]
            self.at(g, c) == old(self).at(g, c).set(i as int, g.value(x, c)) by {
            assert(self.at(g, c).values =~= old(self).at(g, c).set(i as int, g.value(x, c)).values);
        }
    }

    pub fn perform(&mut self, g: &mut Terms, operator: Operator, x: Term) -> (out: Result<Term, Stop>)
        requires old(g).valid(), old(self).known(*old(g)), x < old(g).count()
        ensures
            final(g).extends(*old(g)),
            final(self).live == old(self).live, final(self).values.len() == old(self).values.len(),
            out matches Ok(v) ==> final(self).known(*final(g)) && v < final(g).count()
                && forall|c: Context| admits(old(g).facts, c) && old(self).reached(*old(g), c) ==> {
                    let before = #[trigger] old(self).at(*old(g), c);
                    let (history, result) = perform(operator, old(g).value(x, c), before.history, c.world);
                    final(self).at(*final(g), c) == Store { history, ..before } && final(g).value(v, c) == result
                },
    {
        hide(perform);
        let (history, result) = g.perform(operator, x, self.history, self.live)?;
        self.history = history;
        proof { self.alike(*g, *old(self), *old(g)); }
        Ok(result)
    }

    // Split the paths by the truth of a value.
    pub fn fork(&self, g: &mut Terms, x: Term) -> (out: Result<(State, State), Stop>)
        requires old(g).valid(), self.known(*old(g)), x < old(g).count()
        ensures
            final(g).extends(*old(g)),
            out matches Ok((yes, no)) ==> {
                &&& yes.known(*final(g)) && yes.values.len() == self.values.len()
                &&& no.known(*final(g)) && no.values.len() == self.values.len()
                &&& forall|c: Context|
                    #![trigger self.at(*old(g), c)]
                    #![trigger yes.reached(*final(g), c)]
                    #![trigger no.reached(*final(g), c)]
                    admits(old(g).facts, c) ==> {
                    let holds = truth(old(g).value(x, c), c.world);
                    &&& yes.reached(*final(g), c) == (self.reached(*old(g), c) && holds)
                    &&& no.reached(*final(g), c) == (self.reached(*old(g), c) && !holds)
                    &&& yes.at(*final(g), c) == self.at(*old(g), c)
                    &&& no.at(*final(g), c) == self.at(*old(g), c)
                }
            },
    {
        hide(truth);
        let x = g.restrict(x, self.live)?;
        let test = g.truth(x)?;
        let yes = g.choose(test, self.live, FALSE)?;
        let no = g.choose(test, FALSE, self.live)?;
        let yes = State { live: yes, history: self.history, values: self.values.clone() };
        let no = State { live: no, history: self.history, values: self.values.clone() };
        proof {
            yes.alike(*g, *self, *old(g));
            no.alike(*g, *self, *old(g));
        }
        Ok((yes, no))
    }

    pub fn join(self, g: &mut Terms, other: &State) -> (out: Result<State, Stop>)
        requires
            old(g).valid(), self.known(*old(g)), other.known(*old(g)), self.values.len() == other.values.len(),
        ensures
            final(g).extends(*old(g)),
            out matches Ok(s) ==> {
                &&& s.known(*final(g)) && s.values.len() == self.values.len()
                &&& forall|c: Context|
                    #![trigger s.at(*final(g), c)]
                    #![trigger s.reached(*final(g), c)]
                    #![trigger self.at(*old(g), c)]
                    #![trigger other.at(*old(g), c)]
                    s.reached(*final(g), c) == (self.reached(*old(g), c) || other.reached(*old(g), c))
                    && s.at(*final(g), c) == if self.reached(*old(g), c) { self.at(*old(g), c) }
                        else { other.at(*old(g), c) }
            },
    {
        let live = g.choose(self.live, TRUE, other.live)?;
        let history = g.choose(self.live, self.history, other.history)?;
        let mut values = Vec::new();
        for i in 0..self.values.len()
            invariant
                g.valid(), g.extends(*old(g)), self.known(*old(g)), other.known(*old(g)),
                self.values.len() == other.values.len(), values.len() == i, live < g.count(), history < g.count(),
                forall|k: int| 0 <= k < i ==> #[trigger] values@[k] < g.count(),
                forall|k: int, c: Context| 0 <= k < i ==> #[trigger] g.value(values@[k], c)
                    == if old(g).holds(self.live, c) { old(g).value(self.values@[k], c) }
                        else { old(g).value(other.values@[k], c) },
                forall|c: Context| #[trigger] g.at(live, c)
                    == if old(g).holds(self.live, c) { old(g).at(TRUE, c) } else { old(g).at(other.live, c) },
                forall|c: Context| #[trigger] g.at(history, c)
                    == if old(g).holds(self.live, c) { old(g).at(self.history, c) } else { old(g).at(other.history, c) },
        {
            let value = g.choose(self.live, self.values[i], other.values[i])?;
            values.push(value);
        }
        let out = State { live, history, values };
        proof {
            assert forall|c: Context| true implies #[trigger] out.at(*g, c)
                == if self.reached(*old(g), c) { self.at(*old(g), c) } else { other.at(*old(g), c) } by {
                let from = if self.reached(*old(g), c) { self } else { *other };
                assert(out.at(*g, c).values =~= from.at(*old(g), c).values);
            }
        }
        Ok(out)
    }

    // Join two paths that computed a value.
    pub fn select(mut self, g: &mut Terms, x: Term, mut other: State, y: Term)
        -> (out: Result<(State, Term), Stop>)
        requires
            old(g).valid(), self.known(*old(g)), other.known(*old(g)), self.values.len() == other.values.len(),
            x < old(g).count(), y < old(g).count(),
        ensures
            final(g).extends(*old(g)),
            out matches Ok((s, v)) ==> {
                &&& s.known(*final(g)) && s.values.len() == self.values.len() && v < final(g).count()
                &&& forall|c: Context|
                    #![trigger self.at(*old(g), c)]
                    #![trigger other.at(*old(g), c)]
                    (s.at(*final(g), c), final(g).value(v, c)) == if self.reached(*old(g), c) {
                        (self.at(*old(g), c), old(g).value(x, c))
                    } else { (other.at(*old(g), c), old(g).value(y, c)) }
            },
    {
        let ghost (first, second) = (self, other);
        self.push(x);
        other.push(y);
        let mut joined = self.join(g, &other)?;
        let v = joined.pop();
        proof {
            assert forall|c: Context|
                #![trigger first.at(*old(g), c)]
                #![trigger second.at(*old(g), c)]
                (joined.at(*g, c), g.value(v, c)) == if first.reached(*old(g), c) {
                    (first.at(*old(g), c), old(g).value(x, c))
                } else { (second.at(*old(g), c), old(g).value(y, c)) } by {
                let from = if first.reached(*old(g), c) { first.at(*old(g), c) } else { second.at(*old(g), c) };
                assert(from.push(old(g).value(x, c)).pop().values =~= from.values);
                assert(from.push(old(g).value(y, c)).pop().values =~= from.values);
            }
        }
        Ok((joined, v))
    }
}

}
