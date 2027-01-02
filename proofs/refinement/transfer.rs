//! Check the carried values at a backedge and the contracts at a call or return.
use super::*;
use crate::links::{check_value, invoke};
use crate::data::Kind;
use crate::facts::header_invariant;
use vstd::prelude::*;

verus! {

broadcast use {Terms::extended, Terms::keeps, Terms::grows, Terms::same, Terms::constants, State::lasts, State::keeps};

pub(super) open spec fn established(kinds: Seq<Option<Kind>>, m: Machine) -> bool {
    m.at matches At::Left(s) ==> valid_exit(kinds, s)
}

impl Target {
    fn check_edge(&self, g: &mut Terms, op: &MirOp) -> (out: Result<(), Stop>)
        requires self.known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out is Ok ==> forall|m: Machine, c: Context| admits(old(g).facts, c)
                && #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c)
                ==> established(old(g).facts.carried@, m.step(*op, c.world))
    {
        hide(operate);
        hide(create);
        hide(dispatch);
        let MirOp::Backedge(x) = op else { return Ok(()); };
        let row = self.lookup(g, *x)?;
        let kinds = &g.facts.carried;
        for i in 0..kinds.len()
            invariant g.valid(), g.extends(*old(g)), row < g.count(), kinds == &g.facts.carried,
                forall|c: Context, k: int| admits(g.facts, c) && 0 <= k < i ==>
                    fits(#[trigger] kinds[k], (#[trigger] g.value(row, c)).lookup(k as nat))
        {
            if let Some(kind) = kinds[i] {
                let v = g.part(row, i)?;
                if g.kind(v) != Some(kind) { return Err(Stop::Unsupported); }
            }
        }
        assert forall|m: Machine, c: Context| admits(old(g).facts, c)
            && #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c)
            implies established(old(g).facts.carried@, m.step(*op, c.world)) by {
            broadcast use public_part;
            let v = g.value(row, c);
            assert(m.values[*x] == v);
            if public(v) {
                assert(header_invariant(kinds@, resume(v)));
            }
        }
        Ok(())
    }

    pub(super) fn advance(&mut self, g: &mut Terms, op: &MirOp) -> (out: Result<(), Stop>)
        requires old(self).known(*old(g))
        ensures
            final(g).extends(*old(g)),
            out is Ok ==> final(self).known(*final(g)) && forall|m: Machine, c: Context|
                admits(old(g).facts, c) && #[trigger] old(self).tracks(*old(g), m, c) ==> {
                    let next = m.step(*op, c.world);
                    &&& final(self).tracks(*final(g), next, c)
                    &&& established(old(g).facts.carried@, next) || (exists|stuck: Machine|
                        stuck.at is Stuck && #[trigger] final(self).tracks(*final(g), stuck, c))
                        || !established(old(g).facts.carried@, m)
                }
    {
        hide(Machine::instruction);
        hide(bind);
        let ghost (before, table) = (*self, *g);
        self.check_edge(g, op)?;
        proof { self.persists(*g, table); }
        let ghost middle = *g;
        self.step(g, op)?;
        assert forall|m: Machine, c: Context| admits(table.facts, c) && #[trigger] before.tracks(table, m, c)
            implies self.tracks(*g, m.step(*op, c.world), c)
                && (established(table.facts.carried@, m.step(*op, c.world)) || (exists|stuck: Machine|
                    stuck.at is Stuck && #[trigger] self.tracks(*g, stuck, c))
                    || !established(table.facts.carried@, m)) by {
            assert(before.tracks(middle, m, c));
            if m.at is Running && !before.here.reached(table, c) {
                let stuck = m.go(At::Stuck);
                assert(before.tracks(table, stuck, c));
                assert(before.tracks(middle, stuck, c));
                assert(self.tracks(*g, stuck, c));
            }
        }
        Ok(())
    }

    pub(super) fn check_site(&self, g: &mut Terms, module: &Vec<Mir>, f: &Mir, op: &MirOp, check_result: bool) -> (out: Result<(), Stop>)
        requires self.known(*old(g)), old(g).facts == &f.facts, callee(module@, *f) ==> check_result
        ensures
            final(g).extends(*old(g)),
            out is Ok ==> forall|m: Machine, c: Context| admits(&f.facts, c)
                && #[trigger] self.tracks(*old(g), m, c) && self.here.reached(*old(g), c)
                ==> site(module@, *f, *op, m.values),
    {
        if self.here.live == FALSE { return Ok(()); }
        match op {
            MirOp::Invoke(_, code, x, id, _) => {
                let row = self.lookup(g, *x)?;
                g.published(row)?;
                if !invoke(g, module, *code, *id, row) { return Err(Stop::Unsupported); }
            },
            MirOp::Operate(_, Operator::Call(_) | Operator::Apply, _) => return Err(Stop::Unsupported),
            MirOp::Return(x) => {
                let held = self.lookup(g, *x)?;
                let ghost table = *g;
                let v = g.restrict(held, self.here.live)?;
                assert forall|c: Context| #[trigger] self.here.reached(*old(g), c) implies
                    g.value(v, c) == table.value(held, c) by {
                    assert(table.holds(self.here.live, c));
                    assert(g.at(v, c) == table.at(held, c));
                }
                if check_result && !check_value(g, &f.result, v) { return Err(Stop::Unsupported); }
            },
            _ => {},
        }
        Ok(())
    }
}

}
