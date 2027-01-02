//! Guess which cells are private, and what holds when a loop runs again. The theorem holds for
//! any guess, and the validator checks each one. So none of this code is verified.
use crate::cuts::{Cut, Live, Plan, Template};
use crate::data::{Answer, Contract, Edge, Facts, Hir, Kind, Leaf, Mir, MirOp, Operator};
use crate::facts::{Premises, either};
use crate::source::{self, Way};
use crate::target;
use crate::terms::{FALSE, Node, Stop, Term, Terms};
use crate::wire::Wire;
use std::collections::{BTreeSet, HashMap};

const PASSES: usize = 32;

pub fn keep_private(h: &mut Hir, budget: usize) {
    while let Err(Stop::Shared(slot)) = infer(&Programs::Source(h), &no_facts(), budget) {
        h.private.remove(slot);
    }
}

pub fn keep_private_cells(m: &mut Mir, budget: usize) {
    while let Err(Stop::Shared(slot)) = infer(&Programs::Target(m), &no_facts(), budget) {
        m.private.remove(slot);
    }
}

pub fn plan(sources: &[Hir], m: &Mir, budget: usize) -> Plan {
    let guess =
        |programs: &Programs, facts: &Facts| infer(programs, facts, budget).unwrap_or_default();
    if !repeats(m) {
        return Plan {
            every: Vec::new(),
            typed: Vec::new(),
            calls: Vec::new(),
        };
    }
    let calls = guess(&Programs::Target(m), &m.facts);
    let Some(h) = sources.iter().find(|h| h.symbol == m.symbol) else {
        return Plan {
            every: Vec::new(),
            typed: Vec::new(),
            calls,
        };
    };
    let both = Programs::Both(h, m);
    Plan {
        every: guess(&both, &no_facts()),
        typed: guess(&both, &m.facts),
        calls,
    }
}

impl Cut {
    fn loops_at(&self, label: usize, block: usize) -> bool {
        (self.label, self.block) == (label, block)
    }
}

fn no_facts() -> Facts {
    Facts {
        inputs: Vec::new(),
        answers: Vec::new(),
    }
}

enum Programs<'a> {
    Source(&'a Hir),
    Target(&'a Mir),
    Both(&'a Hir, &'a Mir),
}

// What a program holds when a loop runs again.
struct Arrival {
    label: usize,
    block: usize,
    store: Vec<Term>,
    args: Vec<Term>,
    live: Vec<(usize, Term)>,
}

impl Programs<'_> {
    fn private(&self) -> (usize, usize) {
        match self {
            Self::Source(h) => (h.private.len(), 0),
            Self::Target(m) => (0, m.private.len()),
            Self::Both(h, m) => (h.private.len(), m.private.len()),
        }
    }

    fn arrivals(&self, from: Option<&Cut>, g: &mut Terms) -> Result<Vec<Arrival>, Stop> {
        let source = match self {
            Self::Source(h) | Self::Both(h, _) => source_arrivals(h, from, g)?,
            Self::Target(_) => Vec::new(),
        };
        let target = match self {
            Self::Target(m) | Self::Both(_, m) => target_arrivals(m, from, g)?,
            Self::Source(_) => Vec::new(),
        };
        if !matches!(self, Self::Both(..)) {
            return Ok(source
                .into_iter()
                .chain(target)
                .map(|(_, arrival)| arrival)
                .collect());
        }
        // Both programs take the same paths, so the conditions tell which loops belong together.
        let mut blocks: HashMap<Term, Arrival> = target.into_iter().collect();
        Ok(source
            .into_iter()
            .filter_map(|(live, arrival)| {
                let Arrival {
                    block, args, live, ..
                } = blocks.remove(&live)?;
                Some(Arrival {
                    block,
                    args,
                    live,
                    ..arrival
                })
            })
            .collect())
    }
}

fn source_arrivals(
    h: &Hir,
    from: Option<&Cut>,
    g: &mut Terms,
) -> Result<Vec<(Term, Arrival)>, Stop> {
    let (_, paths) = source::execute(h, from, g)?;
    let mut arrivals = Vec::new();
    for path in paths {
        let Way::Again(label) = path.way else {
            continue;
        };
        if path.state.live == FALSE {
            continue;
        }
        let store = restrict_all(g, &path.state.values, path.state.live)?;
        arrivals.push((
            path.state.live,
            Arrival {
                label,
                block: 0,
                store,
                args: Vec::new(),
                live: Vec::new(),
            },
        ));
    }
    Ok(arrivals)
}

fn target_arrivals(
    m: &Mir,
    from: Option<&Cut>,
    g: &mut Terms,
) -> Result<Vec<(Term, Arrival)>, Stop> {
    let mut target = target::execute(m, from, m.captures, g)?;
    let mut arrivals = Vec::new();
    while let Some((block, state)) = target.next_arrival(g)? {
        if state.live == FALSE {
            continue;
        }
        let args = restrict_all(g, &state.values, state.live)?;
        let mut live = Vec::new();
        for id in live_ids(m, block) {
            if let Ok(x) = target.find(g, id, state.live) {
                live.push((id, g.restrict(x, state.live)?));
            }
        }
        arrivals.push((
            state.live,
            Arrival {
                label: 0,
                block,
                store: Vec::new(),
                args,
                live,
            },
        ));
    }
    Ok(arrivals)
}

fn restrict_all(g: &mut Terms, values: &[Term], live: Term) -> Result<Vec<Term>, Stop> {
    values.iter().map(|x| g.restrict(*x, live)).collect()
}

fn infer(programs: &Programs, facts: &Facts, budget: usize) -> Result<Vec<Cut>, Stop> {
    let mut cuts: Vec<Cut> = Vec::new();
    for _ in 0..PASSES {
        let mut stable = true;
        for start in 0..=cuts.len() {
            let from = start.checked_sub(1).map(|k| &cuts[k]);
            let premises = from.map_or(facts.premises(), |cut| cut.premises(&facts.answers));
            for cut in weaken(programs, from, premises, &cuts, budget)? {
                stable = false;
                match cuts
                    .iter_mut()
                    .find(|known| known.loops_at(cut.label, cut.block))
                {
                    Some(known) => *known = cut,
                    None => cuts.push(cut),
                }
            }
        }
        if stable {
            return Ok(cuts);
        }
    }
    Err(Stop::Unsupported)
}

// The cuts that have to change after one more round.
fn weaken(
    programs: &Programs,
    from: Option<&Cut>,
    premises: Premises,
    cuts: &[Cut],
    budget: usize,
) -> Result<Vec<Cut>, Stop> {
    let mut g = Terms::new(premises, budget);
    let mut changed = Vec::new();
    for arrival in programs.arrivals(from, &mut g)? {
        let old = cuts
            .iter()
            .find(|cut| cut.loops_at(arrival.label, arrival.block));
        let cut = Merge {
            g: &mut g,
            old,
            carried: Vec::new(),
            classes: HashMap::new(),
        }
        .cut(arrival, programs.private())?;
        if old.is_none_or(|old| words(old) != words(&cut)) {
            changed.push(cut);
        }
    }
    Ok(changed)
}

// Values that were equal at every arrival so far belong to one class.
struct Merge<'a, 'b> {
    g: &'a mut Terms<'b>,
    old: Option<&'a Cut>,
    carried: Vec<Contract>,
    classes: HashMap<(Vec<usize>, Term), Template>,
}

impl Merge<'_, '_> {
    fn cut(mut self, arrival: Arrival, private: (usize, usize)) -> Result<Cut, Stop> {
        let store = self.row(&arrival.store, self.old.map(|old| &old.store), private.0)?;
        let args = self.row(&arrival.args, self.old.map(|old| &old.args), private.1)?;
        let mut live = Vec::new();
        for (id, x) in arrival.live {
            let value = match self.old {
                None => self.template(None, x)?,
                Some(old) => match old.live.iter().find(|entry| entry.id == id) {
                    Some(entry) => self.template(Some(&entry.value), x)?,
                    None => continue,
                },
            };
            live.push(Live { id, value });
        }
        Ok(Cut {
            label: arrival.label,
            block: arrival.block,
            carried: self.carried,
            store,
            args,
            live,
        })
    }

    fn row(
        &mut self,
        values: &[Term],
        old: Option<&Vec<Template>>,
        private: usize,
    ) -> Result<Vec<Template>, Stop> {
        if old.is_some_and(|old| old.len() != values.len()) {
            return Err(Stop::Unsupported);
        }
        let mut row = Vec::new();
        for (slot, x) in values.iter().enumerate() {
            let old = old.map(|old| &old[slot]);
            row.push(if slot < private {
                self.cell(slot, old, *x)?
            } else {
                self.template(old, *x)?
            });
        }
        Ok(row)
    }

    // A private cell keeps its place from round to round. If one round creates it and another
    // does not, each round has its own cell.
    fn cell(&mut self, slot: usize, old: Option<&Template>, x: Term) -> Result<Template, Stop> {
        match self.template(old, x)? {
            Template::Field(ready, state, written) => match *written {
                Template::Field(_, _, ref rest)
                    if matches!(**rest, Template::End | Template::Field(..)) =>
                {
                    Ok(Template::Field(ready, state, written))
                }
                _ => Err(Stop::Shared(slot)),
            },
            Template::End => Ok(Template::End),
            _ => Err(Stop::Shared(slot)),
        }
    }

    fn template(&mut self, old: Option<&Template>, x: Term) -> Result<Template, Stop> {
        match (old, self.g.nodes[x]) {
            (None, Node::Field(name, first, rest)) => Ok(Template::Field(
                name,
                Box::new(self.template(None, first)?),
                Box::new(self.template(None, rest)?),
            )),
            (Some(Template::Field(name, a, b)), Node::Field(other, first, rest))
                if *name == other =>
            {
                Ok(Template::Field(
                    other,
                    Box::new(self.template(Some(a), first)?),
                    Box::new(self.template(Some(b), rest)?),
                ))
            }
            (None | Some(Template::End), Node::End) => Ok(Template::End),
            (None, Node::Atom(leaf)) => Ok(Template::Atom(leaf)),
            (Some(Template::Atom(old)), Node::Atom(leaf)) if *old == leaf => {
                Ok(Template::Atom(leaf))
            }
            (None, Node::Bare(code, identity)) => Ok(Template::Bare(code, identity)),
            (Some(Template::Bare(f, old)), Node::Bare(code, identity))
                if (*f, *old) == (code, identity) =>
            {
                Ok(Template::Bare(code, identity))
            }
            (None, Node::Private(slot)) => Ok(Template::Private(slot)),
            (Some(Template::Private(old)), Node::Private(slot)) if *old == slot => {
                Ok(Template::Private(slot))
            }
            (Some(Template::Private(slot)), _) => Err(Stop::Shared(*slot)),
            _ => self.class(old, x),
        }
    }

    fn class(&mut self, old: Option<&Template>, x: Term) -> Result<Template, Stop> {
        self.g.published(x)?;
        let mut key = Vec::new();
        if let Some(old) = old {
            write_template(old, &mut key);
        }
        if let Some(known) = self.classes.get(&(key.clone(), x)) {
            return Ok(copy(known));
        }
        let (absent, value) = self.g.split(x)?;
        let before = old.map(|old| self.known(old));
        let now = value.map(|value| self.contract(value));
        let contract = match (before, now) {
            (Some(Some(a)), Some(b)) => join(&a, &b),
            (Some(Some(a)), None) | (None | Some(None), Some(a)) => a,
            (None | Some(None), None) => Contract {
                kind: None,
                captures: Vec::new(),
            },
        };
        let may_be_absent = absent != FALSE
            || matches!(
                old,
                Some(Template::Optional(..) | Template::Atom(Leaf::Undefined))
            );
        let template = if may_be_absent && contract.kind.is_some() {
            let flag = self.carry(Contract {
                kind: Some(Kind::Boolean),
                captures: Vec::new(),
            });
            Template::Optional(flag, self.carry(contract))
        } else if may_be_absent {
            Template::Carried(self.carry(Contract {
                kind: None,
                captures: Vec::new(),
            }))
        } else {
            Template::Carried(self.carry(contract))
        };
        self.classes.insert((key, x), copy(&template));
        Ok(template)
    }

    fn carry(&mut self, contract: Contract) -> usize {
        self.carried.push(contract);
        self.carried.len() - 1
    }

    // What is known of the values before this arrival, apart from `undefined`.
    fn known(&self, old: &Template) -> Option<Contract> {
        let kind = match old {
            Template::Carried(k) | Template::Optional(_, k) => {
                return self.old.map(|cut| Contract {
                    kind: cut.carried[*k].kind,
                    captures: cut.carried[*k].captures.clone(),
                });
            }
            Template::Atom(Leaf::Undefined) => return None,
            Template::Atom(leaf) => self.g.classify(Node::Atom(*leaf)),
            Template::Bare(code, identity) => Some(Kind::Bare(*code, *identity)),
            Template::Private(_) | Template::End | Template::Field(..) => None,
        };
        Some(Contract {
            kind,
            captures: Vec::new(),
        })
    }

    fn contract(&self, x: Term) -> Contract {
        let kind = self.g.kind(x);
        let captures = if matches!(kind, Some(Kind::Function(_))) {
            self.captures(x)
        } else {
            Vec::new()
        };
        Contract { kind, captures }
    }

    fn captures(&self, f: Term) -> Vec<Option<Kind>> {
        let g = &*self.g;
        match g.nodes[f] {
            Node::Result(Operator::Closure(_), row, _) => (0..)
                .map_while(|i| g.part(row, i).ok())
                .map(|x| g.kind(x))
                .collect(),
            Node::Input(k) => g
                .facts
                .inputs
                .get(k)
                .map_or(Vec::new(), |contract| contract.captures.clone()),
            Node::Choose(_, a, b) => join_kinds(&self.captures(a), &self.captures(b)),
            Node::Result(
                operator @ (Operator::Call(_) | Operator::Get(_) | Operator::Read),
                row,
                _,
            ) => {
                let fitting = |answer: &&Answer| g.applies(answer, operator, row);
                g.facts
                    .answers
                    .iter()
                    .find(fitting)
                    .map_or(Vec::new(), |answer| answer.captures.clone())
            }
            _ => Vec::new(),
        }
    }
}

fn join(a: &Contract, b: &Contract) -> Contract {
    let kind = a.kind.zip(b.kind).and_then(|(a, b)| either(a, b));
    let captures = if matches!(kind, Some(Kind::Function(_))) {
        join_kinds(&a.captures, &b.captures)
    } else {
        Vec::new()
    };
    Contract { kind, captures }
}

fn join_kinds(a: &[Option<Kind>], b: &[Option<Kind>]) -> Vec<Option<Kind>> {
    a.iter()
        .zip(b)
        .map(|(a, b)| a.zip(*b).and_then(|(a, b)| either(a, b)))
        .collect()
}

fn copy(t: &Template) -> Template {
    match t {
        Template::Carried(k) => Template::Carried(*k),
        Template::Optional(absent, k) => Template::Optional(*absent, *k),
        Template::Atom(leaf) => Template::Atom(*leaf),
        Template::Bare(code, identity) => Template::Bare(*code, *identity),
        Template::Private(slot) => Template::Private(*slot),
        Template::End => Template::End,
        Template::Field(name, x, rest) => {
            Template::Field(*name, Box::new(copy(x)), Box::new(copy(rest)))
        }
    }
}

fn write_template(t: &Template, out: &mut Vec<usize>) {
    match t {
        Template::Carried(k) => out.extend([0, *k]),
        Template::Optional(absent, k) => out.extend([1, *absent, *k]),
        Template::Atom(leaf) => {
            out.push(2);
            leaf.write(out);
        }
        Template::Bare(code, identity) => {
            out.extend([3, *code]);
            identity.write(out);
        }
        Template::Private(slot) => out.extend([4, *slot]),
        Template::End => out.push(5),
        Template::Field(name, x, rest) => {
            out.extend([6, *name]);
            write_template(x, out);
            write_template(rest, out);
        }
    }
}

fn words(cut: &Cut) -> Vec<usize> {
    let mut out = Vec::new();
    cut.carried.write(&mut out);
    for template in cut.store.iter().chain(&cut.args) {
        write_template(template, &mut out);
    }
    for entry in &cut.live {
        out.push(entry.id);
        write_template(&entry.value, &mut out);
    }
    out
}

fn edges(op: &MirOp) -> Vec<&Edge> {
    match op {
        MirOp::Br(edge) => vec![edge],
        MirOp::CondBr(_, yes, no) => vec![yes, no],
        _ => Vec::new(),
    }
}

fn repeats(m: &Mir) -> bool {
    let mut passed = BTreeSet::new();
    m.body.iter().any(|op| {
        if let MirOp::Block(label, _) = op {
            passed.insert(*label);
        }
        edges(op).iter().any(|edge| passed.contains(&edge.label))
    })
}

fn defined(op: &MirOp) -> Vec<usize> {
    match op {
        MirOp::Block(_, params) => params.clone(),
        MirOp::Atom(id, _)
        | MirOp::Function(id, _)
        | MirOp::Copy(id, _)
        | MirOp::Row(id, _)
        | MirOp::Project(id, _, _)
        | MirOp::Environment(id, _)
        | MirOp::Operate(id, _, _)
        | MirOp::Invoke(id, ..)
        | MirOp::Cell(id, _, _) => vec![*id],
        MirOp::CondBr(..)
        | MirOp::Br(_)
        | MirOp::Return(_)
        | MirOp::Throw(_)
        | MirOp::Unsupported => Vec::new(),
    }
}

fn used(op: &MirOp) -> Vec<usize> {
    let mut ids: Vec<usize> = edges(op)
        .iter()
        .flat_map(|edge| edge.args.iter().copied())
        .collect();
    match op {
        MirOp::Copy(_, x)
        | MirOp::Project(_, x, _)
        | MirOp::Environment(_, x)
        | MirOp::Operate(_, _, x)
        | MirOp::Invoke(_, _, x, _, _)
        | MirOp::Cell(_, _, x)
        | MirOp::CondBr(x, _, _)
        | MirOp::Return(x)
        | MirOp::Throw(x) => ids.push(*x),
        MirOp::Row(_, slots) => ids.extend(slots.iter().map(|slot| slot.value)),
        MirOp::Block(..)
        | MirOp::Atom(..)
        | MirOp::Function(..)
        | MirOp::Br(_)
        | MirOp::Unsupported => {}
    }
    ids
}

// The values that the target computed before this block and that it uses afterwards.
fn live_ids(m: &Mir, block: usize) -> BTreeSet<usize> {
    let start = m
        .body
        .iter()
        .position(|op| matches!(op, MirOp::Block(label, _) if *label == block))
        .unwrap_or(m.body.len());
    let (before, after) = m.body.split_at(start);
    let computed: BTreeSet<usize> = m
        .args
        .iter()
        .map(|arg| arg.id)
        .chain(before.iter().flat_map(defined))
        .collect();
    after
        .iter()
        .flat_map(used)
        .filter(|id| computed.contains(id))
        .collect()
}
