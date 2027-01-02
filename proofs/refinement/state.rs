use crate::data::Operator;
use crate::semantics::*;
use crate::structure::Value;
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

    pub(super) open spec fn reached(self, g: Terms, c: Context) -> bool {
        g.holds(self.live, c)
    }

    pub(super) open spec fn at(self, g: Terms, c: Context) -> Store {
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

    pub(super) broadcast proof fn keeps(self, g: Terms, old: Terms, c: Context)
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

    // What a function holds when it starts.
    pub(super) fn enter(g: &mut Terms, private: &Vec<usize>) -> (out: Result<(Vec<Name>, State), Stop>)
        requires old(g).valid()
        ensures
            final(g).extends(*old(g)),
            out matches Ok((scope, s)) ==> {
                &&& scope@ == cells(private@) && s.known(*final(g)) && s.values.len() == private.len() && s.live == TRUE
                &&& forall|c: Context| #[trigger] s.at(*final(g), c)
                    == (Store { values: reserved(private@), history: Seq::empty() })
            },
    {
        let mut scope: Vec<Name> = Vec::new();
        let mut s = State { live: TRUE, history: START, values: Vec::new() };
        for i in 0..private.len()
            invariant
                g.valid(), g.extends(*old(g)), s.known(*g), s.values.len() == i,
                s.live == TRUE, s.history == START, scope@ == cells(private@.take(i as int)),
                forall|k: int| 0 <= k < i ==> #[trigger] s.values@[k] == END,
        {
            scope.push(Name::Cell(private[i]));
            s.values.push(END);
            assert(scope@ =~= cells(private@.take(i + 1)));
        }
        assert(private@.take(private.len() as int) =~= private@);
        assert forall|c: Context| #[trigger] s.at(*g, c)
            == (Store { values: reserved(private@), history: Seq::empty() }) by {
            assert(s.at(*g, c).values =~= reserved(private@));
        }
        Ok((scope, s))
    }

    // No path reaches this state.
    pub(super) fn nowhere(width: usize) -> (out: Self)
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

    pub(super) fn leave(&self, g: &mut Terms, exit: Exit, x: Term) -> (out: Result<Self, Stop>)
        requires old(g).valid(), self.known(*old(g)), x < old(g).count()
        ensures
            final(g).extends(*old(g)),
            out matches Ok(out) ==> {
                &&& out.live == self.live && out.values.len() == 2 && out.known(*final(g))
                &&& forall|c: Context| admits(old(g).facts, c) && self.reached(*old(g), c) ==>
                    leave(exit, old(g).value(x, c), self.at(*old(g), c).history)
                        == Some(#[trigger] out.at(*final(g), c))
            },
    {
        broadcast use {State::lasts, State::keeps};
        let ghost before = x;
        if self.live == FALSE { return Ok(Self { values: vec![END, END], ..*self }); }
        let x = g.restrict(x, self.live)?;
        g.published(x)?;
        let tag = match exit { Exit::Throw => TRUE, Exit::Return => FALSE, Exit::Repeat => END };
        let out = Self { values: vec![tag, x], ..*self };
        assert forall|c: Context| admits(old(g).facts, c) && self.reached(*old(g), c) implies
            leave(exit, old(g).value(before, c), self.at(*old(g), c).history)
                == Some(#[trigger] out.at(*g, c)) by {
            assert(g.at(x, c) == old(g).at(before, c));
            assert(out.at(*g, c).values =~= seq![g.value(tag, c), g.value(x, c)]);
        }
        Ok(out)
    }

    pub(super) fn push(&mut self, x: Term)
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

    pub(super) fn pop(&mut self) -> (x: Term)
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

    pub(super) fn set(&mut self, i: usize, x: Term)
        requires i < old(self).values.len()
        ensures
            final(self).live == old(self).live, final(self).values.len() == old(self).values.len(),
            forall|g: Terms| x < g.count() && #[trigger] old(self).known(g) ==> final(self).known(g),
            forall|g: Terms, c: Context| #[trigger] final(self).reached(g, c) == old(self).reached(g, c),
            forall|g: Terms, c: Context| #![trigger old(self).at(g, c)] #![trigger final(self).at(g, c)]
                final(self).at(g, c) == old(self).at(g, c).set(i as int, g.value(x, c)),
    {
        self.values.set(i, x);
        assert forall|g: Terms, c: Context| #![trigger old(self).at(g, c)] #![trigger self.at(g, c)]
            self.at(g, c) == old(self).at(g, c).set(i as int, g.value(x, c)) by {
            assert(self.at(g, c).values =~= old(self).at(g, c).set(i as int, g.value(x, c)).values);
        }
    }

    fn perform(&mut self, g: &mut Terms, operator: Operator, x: Term) -> (out: Result<Term, Stop>)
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

    fn access(&mut self, g: &mut Terms, operator: Operator, slot: usize, x: Term) -> (out: Result<Term, Stop>)
        requires old(g).valid(), old(self).known(*old(g)), x < old(g).count()
        ensures
            final(g).extends(*old(g)),
            final(self).live == old(self).live, final(self).values.len() == old(self).values.len(),
            out matches Ok(v) ==> final(self).known(*final(g)) && v < final(g).count()
                && forall|c: Context| old(self).reached(*old(g), c) ==>
                    access(operator, slot as int, old(g).value(x, c).lookup(1), #[trigger] old(self).at(*old(g), c))
                        == Some((final(self).at(*final(g), c), final(g).value(v, c))),
    {
        broadcast use {State::lasts, State::keeps};
        if slot >= self.values.len() { return Err(Stop::Unsupported); }
        let held = self.values[slot];
        let (ready, written) = (g.part(held, 0)?, g.part(held, 1)?);
        proof {
            assert forall|c: Context| true implies {
                let s = #[trigger] self.at(*old(g), c);
                &&& s.values.len() == self.values.len()
                &&& s.values[slot as int].lookup(0) == g.value(ready, c)
                &&& s.values[slot as int].lookup(1) == g.value(written, c)
            } by { assert(self.at(*old(g), c).values[slot as int] == g.value(held, c)); }
        }
        let cell = match operator {
            Operator::Ready => return Ok(ready),
            Operator::Read => {
                let initialized = g.restrict(ready, self.live)?;
                if initialized != TRUE { return Err(Stop::Unsupported); }
                let row = g.restrict(written, self.live)?;
                let value = g.part(row, 0)?;
                assert forall|c: Context| self.reached(*old(g), c) implies {
                    let held = (#[trigger] self.at(*old(g), c)).values[slot as int];
                    held.lookup(0) == bit(true) && held.lookup(1) == g.value(row, c)
                } by {
                    assert(old(g).holds(self.live, c));
                    assert(g.at(initialized, c) == old(g).at(ready, c));
                    assert(g.at(row, c) == old(g).at(written, c));
                }
                return Ok(value);
            },
            Operator::Write => {
                let x = g.part(x, 1)?;
                let row = g.field(0, x, END)?;
                g.pair(ready, row)?
            },
            Operator::Initialize => {
                let row = g.restrict(written, self.live)?;
                g.part(row, 0)?;
                assert forall|c: Context| self.reached(*old(g), c) implies
                    (#[trigger] self.at(*old(g), c)).values[slot as int].lookup(1) == g.value(row, c) by {
                    assert(old(g).holds(self.live, c));
                    assert(g.at(row, c) == old(g).at(written, c));
                }
                g.pair(TRUE, row)?
            },
            _ => return Err(Stop::Shared(slot)),
        };
        self.set(slot, cell);
        assert forall|c: Context| true implies
            self.at(*g, c) == (#[trigger] old(self).at(*old(g), c)).set(slot as int, g.value(cell, c)) by {
            assert(old(self).at(*g, c) == old(self).at(*old(g), c));
        }
        Ok(END)
    }

    // Split the caller after recording the call, before making its result available.
    pub(super) fn invoke(&mut self, g: &mut Terms, op: Operator, row: Term)
        -> (out: Result<(Term, State, Term), Stop>)
        requires old(g).valid(), old(self).known(*old(g)), row < old(g).count(), op is Apply || op is Call
        ensures
            final(g).extends(*old(g)),
            out matches Ok((value, caught, error)) ==> {
                &&& final(self).known(*final(g)) && caught.known(*final(g))
                &&& final(self).values.len() == old(self).values.len() && caught.values.len() == old(self).values.len()
                &&& value < final(g).count() && error < final(g).count()
                &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] final(self).reached(*final(g), c)
                    ==> old(self).reached(*old(g), c) && dispatch(op, old(g).value(row, c), old(self).at(*old(g), c), c.world)
                        == Some((final(self).at(*final(g), c), Ok(final(g).value(value, c))))
                &&& forall|c: Context| admits(old(g).facts, c) && #[trigger] caught.reached(*final(g), c)
                    ==> old(self).reached(*old(g), c) && dispatch(op, old(g).value(row, c), old(self).at(*old(g), c), c.world)
                        == Some((caught.at(*final(g), c), Err(final(g).value(error, c))))
            },
    {
        broadcast use {State::lasts, State::keeps};
        if self.live == FALSE { return Ok((END, State::nowhere(self.values.len()), END)); }
        g.published(row)?;
        let value = self.perform(g, op, row)?;
        let ghost (after, table) = (*self, *g);
        let raised = g.intern(Node::Raised(self.history))?;
        let error = g.intern(Node::Payload(self.history))?;
        let test = g.test(raised, TRUE, FALSE)?;
        let caught = g.choose(test, self.live, FALSE)?;
        let normal = g.choose(test, FALSE, self.live)?;
        let caught = State { live: caught, values: self.values.clone(), history: self.history };
        self.live = normal;
        proof {
            caught.alike(*g, after, table);
            self.alike(*g, after, table);
            assert forall|c: Context| admits(old(g).facts, c) && old(self).reached(*old(g), c) implies {
                let h = old(self).at(*old(g), c).history.push(called(op, old(g).value(row, c)));
                &&& after.at(table, c).history == h
                &&& #[trigger] g.holds(test, c) == (exception(c.world, h) is Some)
                &&& exception(c.world, h) matches Some(x) ==> g.value(error, c) == x
            } by {
                assert(after.at(table, c).history == g.at(self.history, c).calls());
            }
        }
        Ok((value, caught, error))
    }

    pub(super) fn operate(&mut self, g: &mut Terms, operator: Operator, x: Term) -> (out: Result<Term, Stop>)
        requires old(g).valid(), old(self).known(*old(g)), x < old(g).count()
        ensures
            final(g).extends(*old(g)),
            final(self).live == old(self).live, final(self).values.len() == old(self).values.len(),
            forall|c: Context| #[trigger] final(self).reached(*final(g), c) == old(self).reached(*old(g), c),
            out matches Ok(v) ==> final(self).known(*final(g)) && v < final(g).count()
                && forall|c: Context| admits(old(g).facts, c) && old(self).reached(*old(g), c) ==>
                    operate(operator, old(g).value(x, c), #[trigger] old(self).at(*old(g), c), c.world)
                        == Some((final(self).at(*final(g), c), final(g).value(v, c))),
    {
        hide(perform);
        hide(access);
        broadcast use {State::keeps, public_part};
        // What follows an exit cannot pass a cell on.
        if self.live == FALSE { return Ok(END); }
        if !matches!(operator, Operator::Closure(_)) {
            if let Ok(first) = g.part(x, 0) {
                proof { g.unfolds(first); }
                if let Node::Private(slot) = g.nodes[first] { return self.access(g, operator, slot, x); }
            }
            g.published(x)?;
            assert forall|c: Context| admits(g.facts, c) implies
                !((#[trigger] g.value(x, c)).lookup(0) is Variant) by {
                assert(public(g.at(x, c).value()));
                assert(public(g.value(x, c).lookup(0)));
            }
        }
        self.perform(g, operator, x)
    }

    pub(super) fn create(&mut self, g: &mut Terms, variable: usize, slot: Option<usize>, initial: Term)
        -> (out: Result<Term, Stop>)
        requires old(g).valid(), old(self).known(*old(g)), initial < old(g).count(),
            slot matches Some(i) ==> i < old(self).values.len()
        ensures
            final(g).extends(*old(g)),
            final(self).live == old(self).live, final(self).values.len() == old(self).values.len(),
            forall|c: Context| #[trigger] final(self).reached(*final(g), c) == old(self).reached(*old(g), c),
            out matches Ok(v) ==> final(self).known(*final(g)) && v < final(g).count()
                && forall|c: Context| admits(old(g).facts, c) && old(self).reached(*old(g), c) ==>
                    create(variable, match slot { Some(i) => Some(i as int), None => None }, old(g).value(initial, c),
                        #[trigger] old(self).at(*old(g), c), c.world)
                        == Some((final(self).at(*final(g), c), final(g).value(v, c))),
    {
        hide(operate);
        broadcast use {State::lasts, State::keeps};
        let Some(i) = slot else { return self.operate(g, Operator::Cell(variable), initial); };
        if self.live == FALSE { return Ok(END); }
        let held = self.values[i];
        let empty = g.restrict(held, self.live)?;
        if empty != END { return Err(Stop::Shared(i)); }
        assert forall|c: Context| self.reached(*old(g), c) implies
            (#[trigger] self.at(*old(g), c)).values[i as int] is End by {
            assert(old(g).holds(self.live, c));
            assert(g.at(empty, c) == old(g).at(held, c));
            assert(self.at(*old(g), c).values[i as int] == old(g).value(held, c));
        }
        let ready = if initial == END {
            FALSE
        } else {
            g.part(initial, 0)?;
            TRUE
        };
        let content = g.pair(ready, initial)?;
        self.set(i, content);
        let reference = g.private(i)?;
        assert forall|c: Context| true implies
            self.at(*g, c) == (#[trigger] old(self).at(*old(g), c)).set(i as int, cell(old(g).value(initial, c))) by {
            assert(old(self).at(*g, c) == old(self).at(*old(g), c));
            assert(g.value(content, c) == cell(old(g).value(initial, c)));
        }
        Ok(reference)
    }

    // Split the paths by the truth of a value.
    pub(super) fn fork(&self, g: &mut Terms, x: Term) -> (out: Result<(State, State), Stop>)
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

    pub(super) fn join(self, g: &mut Terms, other: &State) -> (out: Result<State, Stop>)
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
    pub(super) fn select(mut self, g: &mut Terms, x: Term, mut other: State, y: Term)
        -> (out: Result<(State, Term), Stop>)
        requires
            old(g).valid(), self.known(*old(g)), other.known(*old(g)), self.values.len() == other.values.len(),
            x < old(g).count(), y < old(g).count(),
        ensures
            final(g).extends(*old(g)),
            out matches Ok((s, v)) ==> {
                &&& s.known(*final(g)) && s.values.len() == self.values.len() && v < final(g).count()
                &&& forall|c: Context| #[trigger] s.reached(*final(g), c)
                    == (self.reached(*old(g), c) || other.reached(*old(g), c))
                &&& forall|c: Context|
                    #![trigger s.reached(*final(g), c)]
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
                #![trigger joined.reached(*g, c)]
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
