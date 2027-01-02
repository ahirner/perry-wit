//! What a proof knows when control jumps back to the start of a loop. A cut is a guess. Every
//! round checks that each jump meets a cut, so a wrong guess only loses the proof.
use crate::contracts::check_value;
use crate::data::{Answer, Contract, Kind, Leaf, Operator};
use crate::facts::{Premises, admits};
use crate::machine::{At, Machine};
use crate::semantics::*;
use crate::state::State;
use crate::structure::Value;
use crate::terms::*;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants, State::lasts, State::keeps};

// How a value is made of those that the loop carries from round to round.
pub enum Template {
    Carried(usize),
    // `undefined` if the first carried value is `true`, and the second one otherwise.
    Optional(usize, usize),
    Atom(Leaf),
    Bare(usize, Leaf),
    Private(usize),
    End,
    Field(usize, Box<Template>, Box<Template>),
}

pub struct Live {
    pub id: usize,
    pub value: Template,
}

pub struct Cut {
    // The loop in the source and its first block in the target.
    pub label: usize,
    pub block: usize,
    pub carried: Vec<Contract>,
    // What the source holds.
    pub store: Vec<Template>,
    // The private cells of the target, then the arguments of the block.
    pub args: Vec<Template>,
    // What the target computed before the loop.
    pub live: Vec<Live>,
}

// The cuts that the proofs of one function use.
pub struct Plan {
    pub every: Vec<Cut>,
    pub typed: Vec<Cut>,
    // For the calls of the target, without its source.
    pub calls: Vec<Cut>,
}

pub open spec fn fill(t: Template, carried: spec_fn(int) -> Data) -> Data
    decreases t
{
    match t {
        Template::Carried(k) => carried(k as int),
        Template::Optional(absent, k) =>
            if carried(absent as int) == bit(true) { Value::Atom(Leaf::Undefined) } else { carried(k as int) },
        Template::Atom(leaf) => Value::Atom(leaf),
        Template::Bare(code, identity) => bare(code, identity),
        Template::Private(slot) => private(slot),
        Template::End => Value::End,
        Template::Field(name, x, rest) => field(name, fill(*x, carried), fill(*rest, carried)),
    }
}

pub open spec fn fills(templates: Seq<Template>, c: Context) -> Store {
    Store { values: templates.map_values(|t: Template| fill(t, c.inputs)), history: c.before }
}

impl Cut {
    pub open spec fn premises_spec<'a>(&'a self, answers: &'a Vec<Answer>) -> Premises<'a> {
        Premises { inputs: &self.carried, answers }
    }

    #[verifier::when_used_as_spec(premises_spec)]
    pub fn premises<'a>(&'a self, answers: &'a Vec<Answer>) -> (out: Premises<'a>)
        ensures out == self.premises_spec(answers)
    {
        Premises { inputs: &self.carried, answers }
    }

    // Whether control is on its way to the loop, and the machine holds what the cut tells.
    pub open spec fn lands(self, cells: Seq<Name>, m: Machine, c: Context) -> bool {
        &&& m.cells == cells && m.at == At::Jump(self.block, fills(self.args@, c))
        &&& forall|i: int| 0 <= i < self.live.len() ==> m.values.contains_key((#[trigger] self.live@[i]).id)
            && m.values[self.live@[i].id] == fill(self.live@[i].value, c.inputs)
    }
}

// Whether the next round starts with the values of these terms.
pub open spec fn drawn(g: Terms, row: Seq<Term>, c: Context, next: Context) -> bool {
    &&& next.world == c.world
    &&& forall|k: int| 0 <= k < row.len() ==> #[trigger] (next.inputs)(k) == g.value(row[k], c)
}

pub open spec fn listed(g: Terms, row: Seq<Term>) -> bool {
    forall|k: int| 0 <= k < row.len() ==> #[trigger] row[k] < g.count()
}

pub broadcast proof fn stays_drawn(g: Terms, old: Terms, row: Seq<Term>, c: Context, next: Context)
    requires g.extends(old), listed(old, row)
    ensures
        #![trigger g.extends(old), drawn(g, row, c, next)]
        #![trigger g.extends(old), drawn(old, row, c, next)]
        drawn(g, row, c, next) == drawn(old, row, c, next), listed(g, row),
{
    assert forall|k: int| 0 <= k < row.len() implies g.value(row[k], c) == old.value(#[trigger] row[k], c) by {}
}

impl Terms<'_> {
    // The values that a round starts with.
    pub fn carried(&mut self, n: usize) -> (out: Result<Vec<Term>, Stop>)
        requires old(self).valid()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(row) ==> listed(*final(self), row@) && row.len() == n
                && forall|c: Context| #[trigger] admits(old(self).facts, c) ==> drawn(*final(self), row@, c, c),
    {
        let mut row = Vec::new();
        for k in 0..n
            invariant
                self.extends(*old(self)), listed(*self, row@), row.len() == k,
                forall|c: Context| #[trigger] admits(old(self).facts, c) ==> drawn(*self, row@, c, c),
        {
            broadcast use stays_drawn;
            let ghost (before, table) = (row@, *self);
            let x = self.input(k)?;
            row.push(x);
            assert forall|c: Context| #[trigger] admits(old(self).facts, c) implies drawn(*self, row@, c, c) by {
                assert(drawn(table, before, c, c));
                assert(drawn(*self, before, c, c));
                assert forall|j: int| 0 <= j < row.len() implies #[trigger] (c.inputs)(j) == self.value(row[j], c) by {
                    if j < k { assert(before[j] == row[j]); }
                }
            }
        }
        Ok(row)
    }

    pub fn fill(&mut self, t: &Template, row: &Vec<Term>) -> (out: Result<Term, Stop>)
        requires old(self).valid(), listed(*old(self), row@)
        ensures
            final(self).extends(*old(self)),
            out matches Ok(x) ==> x < final(self).count() && forall|c: Context, next: Context|
                #[trigger] drawn(*old(self), row@, c, next) ==> final(self).value(x, c) == fill(*t, next.inputs),
        decreases t
    {
        broadcast use stays_drawn;
        match t {
            Template::Carried(k) => if *k < row.len() { Ok(row[*k]) } else { Err(Stop::Unsupported) },
            Template::Optional(absent, k) => {
                if *absent >= row.len() || *k >= row.len() { return Err(Stop::Unsupported); }
                let undefined = self.atom(Leaf::Undefined)?;
                self.choose(row[*absent], undefined, row[*k])
            },
            Template::Atom(leaf) => self.atom(*leaf),
            Template::Bare(code, identity) => self.bare(*code, *identity),
            Template::Private(slot) => self.private(*slot),
            Template::End => Ok(END),
            Template::Field(name, x, rest) => {
                let x = self.fill(x, row)?;
                let rest = self.fill(rest, row)?;
                self.field(*name, x, rest)
            },
        }
    }

    // Whether two terms agree wherever this condition holds.
    pub fn agree(&mut self, x: Term, y: Term, live: Term) -> (out: Result<bool, Stop>)
        requires old(self).valid(), x < old(self).count(), y < old(self).count(), live < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(same) && same ==> forall|c: Context| #[trigger] old(self).holds(live, c) ==>
                old(self).at(x, c) == old(self).at(y, c),
    {
        if x == y { return Ok(true); }
        let ghost table = *self;
        let (a, b) = (self.restrict(x, live)?, self.restrict(y, live)?);
        assert forall|c: Context| a == b && #[trigger] old(self).holds(live, c) implies
            old(self).at(x, c) == old(self).at(y, c) by {
            assert(self.at(a, c) == table.at(x, c));
            assert(self.at(b, c) == table.at(y, c));
        }
        Ok(a == b)
    }

    // Whether one condition holds wherever another one does.
    pub fn implies(&mut self, given: Term, t: Term) -> (out: Result<bool, Stop>)
        requires old(self).valid(), given < old(self).count(), t < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok(yes) && yes ==> forall|c: Context| #[trigger] old(self).holds(given, c) ==> old(self).holds(t, c),
    {
        if given == t { return Ok(true); }
        let covers = self.choose(given, t, TRUE)?;
        assert forall|c: Context| covers == TRUE && #[trigger] old(self).holds(given, c) implies old(self).holds(t, c) by {
            assert(self.at(covers, c) == self.at(TRUE, c));
        }
        Ok(covers == TRUE)
    }

    // Whether the values of these terms satisfy the contracts that the next round relies on.
    pub fn supplies(&self, contracts: &Vec<Contract>, row: &Vec<Term>) -> (out: Result<bool, Stop>)
        requires self.valid(), listed(*self, row@)
        ensures out matches Ok(yes) && yes ==> row.len() == contracts.len()
            && forall|c: Context, next: Context| admits(self.facts, c) && #[trigger] drawn(*self, row@, c, next)
                && (forall|k: int| k < 0 || k >= row.len() ==> public(#[trigger] (next.inputs)(k))) ==>
                    admits(Premises { inputs: contracts, answers: self.facts.answers }, next),
    {
        if row.len() != contracts.len() { return Ok(false); }
        for k in 0..row.len()
            invariant
                self.valid(), listed(*self, row@), row.len() == contracts.len(),
                forall|j: int, c: Context| 0 <= j < k && admits(self.facts, c) ==>
                    public(self.value(#[trigger] row[j], c)) && crate::facts::satisfies(contracts[j], #[trigger] self.value(row[j], c)),
        {
            self.published(row[k])?;
            if !check_value(self, &contracts[k], row[k]) { return Ok(false); }
        }
        assert forall|c: Context, next: Context| admits(self.facts, c) && #[trigger] drawn(*self, row@, c, next)
            && (forall|k: int| k < 0 || k >= row.len() ==> public(#[trigger] (next.inputs)(k))) implies
                admits(Premises { inputs: contracts, answers: self.facts.answers }, next) by {
            assert forall|k: int| public(#[trigger] (next.inputs)(k)) by {
                if 0 <= k < row.len() { assert(public(self.value(row[k], c))); }
            }
            assert forall|k: int| 0 <= k < contracts.len() implies
                crate::facts::satisfies(#[trigger] contracts[k], (next.inputs)(k)) by {
                assert((next.inputs)(k) == self.value(row[k], c));
            }
        }
        Ok(true)
    }
}

// The terms that a jump seems to carry. Nothing relies on them before they are checked.
pub struct Guess {
    row: Vec<Option<Term>>,
}

impl Guess {
    pub closed spec fn listed(self, g: Terms) -> bool {
        forall|k: int| 0 <= k < self.row.len() ==> ((#[trigger] self.row@[k]) matches Some(x) ==> x < g.count())
    }

    pub broadcast proof fn lasts(self, g: Terms, old: Terms)
        requires #[trigger] g.extends(old), #[trigger] self.listed(old)
        ensures self.listed(g)
    {
    }

    pub fn new(n: usize) -> (out: Self)
        ensures forall|g: Terms| out.listed(g)
    {
        let mut row = Vec::new();
        for k in 0..n
            invariant forall|j: int| 0 <= j < row.len() ==> #[trigger] row@[j] is None
        {
            row.push(None);
        }
        Self { row }
    }

    pub fn draw(&mut self, g: &mut Terms, templates: &Vec<Template>, values: &Vec<Term>, live: Term) -> (out: Result<(), Stop>)
        requires
            old(g).valid(), old(self).listed(*old(g)), live < old(g).count(),
            forall|k: int| 0 <= k < values.len() ==> #[trigger] values[k] < old(g).count(),
        ensures final(g).extends(*old(g)), final(self).listed(*final(g))
    {
        for i in 0..templates.len()
            invariant
                g.extends(*old(g)), self.listed(*g), live < g.count(),
                forall|k: int| 0 <= k < values.len() ==> #[trigger] values[k] < old(g).count(),
        {
            if i >= values.len() { return Ok(()); }
            self.take(g, &templates[i], values[i], live)?;
        }
        Ok(())
    }

    pub fn take(&mut self, g: &mut Terms, t: &Template, x: Term, live: Term) -> (out: Result<(), Stop>)
        requires old(g).valid(), old(self).listed(*old(g)), x < old(g).count(), live < old(g).count()
        ensures final(g).extends(*old(g)), final(self).listed(*final(g))
        decreases t
    {
        match t {
            Template::Field(name, a, b) => {
                proof { g.unfolds(x); }
                if let Node::Field(other, y, rest) = g.nodes[x] {
                    self.take(g, a, y, live)?;
                    self.take(g, b, rest, live)?;
                }
            },
            Template::Carried(k) => {
                let x = g.restrict(x, live)?;
                self.set(Ghost(*g), *k, x);
            },
            Template::Optional(absent, k) => {
                let x = g.restrict(x, live)?;
                let (missing, value) = g.split(x)?;
                self.set(Ghost(*g), *absent, missing);
                if let Some(value) = value { self.set(Ghost(*g), *k, value); }
            },
            _ => {},
        }
        Ok(())
    }

    fn set(&mut self, Ghost(g): Ghost<Terms>, k: usize, x: Term)
        requires old(self).listed(g), x < g.count()
        ensures final(self).listed(g)
    {
        if k < self.row.len() && self.row[k].is_none() { self.row.set(k, Some(x)); }
    }

    // A value that no path provides can be any value that satisfies its contract.
    pub fn complete(self, g: &mut Terms, contracts: &Vec<Contract>) -> (out: Result<Vec<Term>, Stop>)
        requires old(g).valid(), self.listed(*old(g))
        ensures final(g).extends(*old(g)), out matches Ok(row) ==> listed(*final(g), row@)
    {
        let mut row = Vec::new();
        for k in 0..self.row.len()
            invariant g.extends(*old(g)), self.listed(*old(g)), listed(*g, row@)
        {
            let x = match self.row[k] {
                Some(x) => x,
                None if k < contracts.len() => g.sample(&contracts[k])?,
                None => END,
            };
            row.push(x);
        }
        Ok(row)
    }
}

impl Terms<'_> {
    // When a value is `undefined`, and the value otherwise.
    pub fn split(&mut self, x: Term) -> (out: Result<(Term, Option<Term>), Stop>)
        requires old(self).valid(), x < old(self).count()
        ensures
            final(self).extends(*old(self)),
            out matches Ok((absent, value)) ==> absent < final(self).count()
                && (value matches Some(v) ==> v < final(self).count()),
        decreases x
    {
        proof { self.unfolds(x); }
        match self.nodes[x] {
            Node::Atom(Leaf::Undefined) => Ok((TRUE, None)),
            Node::Choose(t, a, b) => {
                let (first, x) = self.split(a)?;
                let (second, y) = self.split(b)?;
                let absent = self.choose(t, first, second)?;
                let value = match (x, y) {
                    (Some(x), Some(y)) => Some(self.choose(t, x, y)?),
                    (x, None) => x,
                    (None, y) => y,
                };
                Ok((absent, value))
            },
            _ => Ok((FALSE, Some(x))),
        }
    }

    fn sample(&mut self, contract: &Contract) -> (out: Result<Term, Stop>)
        requires old(self).valid()
        ensures final(self).extends(*old(self)), out matches Ok(x) ==> x < final(self).count()
    {
        let Some(Kind::Function(code)) = contract.kind else { return self.plain(contract.kind); };
        let mut environment = END;
        let mut i = contract.captures.len();
        while i != 0
            invariant self.extends(*old(self)), environment < self.count(), i <= contract.captures.len()
            decreases i
        {
            i -= 1;
            let x = self.plain(contract.captures[i])?;
            environment = self.field(i, x, environment)?;
        }
        if environment == END { return self.bare(code, Leaf::Anonymous); }
        self.intern(Node::Result(Operator::Closure(code), environment, START))
    }

    fn plain(&mut self, kind: Option<Kind>) -> (out: Result<Term, Stop>)
        requires old(self).valid()
        ensures final(self).extends(*old(self)), out matches Ok(x) ==> x < final(self).count()
    {
        let leaf = match kind {
            None | Some(Kind::Undefined) => Leaf::Undefined,
            Some(Kind::Null) => Leaf::Null,
            Some(Kind::Boolean) => return Ok(FALSE),
            Some(Kind::Number) => Leaf::Number(0),
            Some(Kind::Text) => Leaf::Text(0),
            Some(Kind::BigInt) => Leaf::BigInt(0),
            Some(Kind::Record(layout)) => Leaf::Record(layout, 0),
            Some(Kind::AnyRecord) => Leaf::Record(0, 0),
            Some(Kind::Function(code)) => return self.bare(code, Leaf::Anonymous),
            Some(Kind::Bare(code, identity)) => return self.bare(code, identity),
        };
        self.atom(leaf)
    }
}

impl State {
    // What the templates tell if the carried values are those of the row.
    pub fn fill(g: &mut Terms, templates: &Vec<Template>, row: &Vec<Term>) -> (out: Result<State, Stop>)
        requires old(g).valid(), listed(*old(g), row@)
        ensures
            final(g).extends(*old(g)),
            out matches Ok(s) ==> s.known(*final(g)) && s.live == TRUE && s.values.len() == templates.len()
                && forall|c: Context, next: Context| #[trigger] drawn(*old(g), row@, c, next) ==>
                    s.at(*final(g), c) == (Store { history: c.before, ..fills(templates@, next) }),
    {
        broadcast use stays_drawn;
        let mut s = State { live: TRUE, history: START, values: Vec::new() };
        for i in 0..templates.len()
            invariant
                g.extends(*old(g)), listed(*old(g), row@), s.known(*g), s.values.len() == i, s.live == TRUE, s.history == START,
                forall|k: int, c: Context, next: Context| 0 <= k < i && #[trigger] drawn(*old(g), row@, c, next) ==>
                    g.value(#[trigger] s.values@[k], c) == fill(templates@[k], next.inputs),
        {
            let ghost (before, table) = (s.values@, *g);
            let x = g.fill(&templates[i], row)?;
            s.values.push(x);
            assert forall|k: int, c: Context, next: Context| 0 <= k < i + 1 && #[trigger] drawn(*old(g), row@, c, next) implies
                g.value(#[trigger] s.values@[k], c) == fill(templates@[k], next.inputs) by {
                assert(drawn(table, row@, c, next));
                if k < i { assert(s.values@[k] == before[k] && before[k] < table.count()); }
            }
        }
        assert forall|c: Context, next: Context| #[trigger] drawn(*old(g), row@, c, next) implies
            s.at(*g, c) == (Store { history: c.before, ..fills(templates@, next) }) by {
            assert(s.at(*g, c).values =~= fills(templates@, next).values) by {
                assert forall|k: int| 0 <= k < templates.len() implies
                    s.at(*g, c).values[k] == #[trigger] fills(templates@, next).values[k] by {
                    assert(g.value(s.values@[k], c) == fill(templates@[k], next.inputs));
                }
            }
        }
        Ok(s)
    }

    // Whether the values are those that the templates tell wherever this condition holds.
    pub fn meets(&self, g: &mut Terms, templates: &Vec<Template>, row: &Vec<Term>, live: Term) -> (out: Result<bool, Stop>)
        requires old(g).valid(), self.known(*old(g)), listed(*old(g), row@), live < old(g).count()
        ensures
            final(g).extends(*old(g)),
            out matches Ok(same) && same ==> forall|c: Context, next: Context|
                old(g).holds(live, c) && #[trigger] drawn(*old(g), row@, c, next) ==>
                    self.at(*old(g), c).values == fills(templates@, next).values,
    {
        broadcast use stays_drawn;
        let wanted = State::fill(g, templates, row)?;
        let ghost table = *g;
        if self.values.len() != wanted.values.len() { return Ok(false); }
        for i in 0..self.values.len()
            invariant
                g.extends(table), table.extends(*old(g)), self.known(table), wanted.known(table), live < table.count(),
                self.values.len() == wanted.values.len(),
                forall|k: int, c: Context| 0 <= k < i && #[trigger] table.holds(live, c) ==>
                    table.at(#[trigger] self.values@[k], c) == table.at(wanted.values@[k], c),
        {
            if !g.agree(self.values[i], wanted.values[i], live)? { return Ok(false); }
            assert forall|c: Context| #[trigger] table.holds(live, c) implies
                table.at(self.values@[i as int], c) == table.at(wanted.values@[i as int], c) by {
                assert(g.holds(live, c));
            }
        }
        assert forall|c: Context, next: Context| old(g).holds(live, c) && #[trigger] drawn(*old(g), row@, c, next) implies
            self.at(*old(g), c).values == fills(templates@, next).values by {
            assert(table.holds(live, c));
            assert(self.at(table, c).values =~= wanted.at(table, c).values) by {
                assert forall|k: int| 0 <= k < self.values.len() implies
                    #[trigger] self.at(table, c).values[k] == wanted.at(table, c).values[k] by {
                    assert(table.at(self.values@[k], c) == table.at(wanted.values@[k], c));
                }
            }
        }
        Ok(true)
    }
}

}
