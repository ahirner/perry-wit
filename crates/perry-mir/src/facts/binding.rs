use super::{
    Argument, ArgumentDomain, Contract, Delta, Demand, Fact, Port, ResultDomain, ValueState,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Signature {
    pub(super) args: Vec<ArgumentDomain>,
    pub(super) results: Vec<ResultDomain>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ContextKey<F> {
    pub(super) function: F,
    pub(super) signature: Signature,
    pub(super) specialize: bool,
}

fn mismatches<T: Eq>(a: &[T], b: &[T]) -> usize {
    a.len().abs_diff(b.len())
        + a.iter()
            .zip(b)
            .filter(|(left, right)| left != right)
            .count()
}

impl Signature {
    fn distance(&self, other: &Self) -> usize {
        mismatches(&self.args, &other.args) + mismatches(&self.results, &other.results)
    }

    fn adjust(&self, distance: usize, delta: Delta) -> usize {
        let (was, now) = match delta {
            Delta::Input(position, old, new) => {
                let wanted = self.args.get(position);
                (wanted == Some(&old), wanted == Some(&new))
            }
            Delta::Output(position, old, new) => {
                let wanted = self.results.get(position);
                (wanted == Some(&old), wanted == Some(&new))
            }
        };
        match (was, now) {
            (true, false) => distance + 1,
            (false, true) => distance - 1,
            _ => distance,
        }
    }
}

pub(super) trait Operands {
    fn input_count(&self) -> usize;
    fn output_count(&self) -> usize;
    fn state(&self, i: usize) -> ValueState;
    fn argument(&self, i: usize) -> (Argument, ValueState);
    fn demand(&self, i: usize) -> Demand;
}

fn missing<S: Operands>(call: &S, start: usize) -> Option<usize> {
    (start..call.input_count()).find(|&i| call.state(i).facts().domain == Fact::Bottom)
}

fn signature<S: Operands>(call: &S, contract: Contract<'_>) -> Signature {
    let args = (0..call.input_count())
        .map(|i| {
            let (kind, state) = call.argument(i);
            contract.input(i, kind, state)
        })
        .collect();
    let results = (0..call.output_count())
        .map(|i| contract.output(i, call.demand(i)))
        .collect();
    Signature { args, results }
}

#[derive(Default)]
pub(super) struct Family {
    pub(super) precise: Vec<usize>,
    pub(super) summary: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Status {
    Waiting(usize),
    Current(usize),
    Stale(usize),
}

/// One mismatch count per inspected signature. New units append to the family.
/// A value change adjusts just its coordinate in each count.
pub(super) struct Binding {
    status: Status,
    distances: Vec<usize>,
}

impl Default for Binding {
    fn default() -> Self {
        Self {
            status: Status::Waiting(0),
            distances: Vec::new(),
        }
    }
}

impl Binding {
    pub(super) fn child(&self) -> Option<usize> {
        match self.status {
            Status::Current(child) | Status::Stale(child) => Some(child),
            Status::Waiting(_) => None,
        }
    }

    fn observe<F>(&mut self, units: &[usize], keys: &[ContextKey<F>], delta: Delta) {
        let Some(child) = self.child() else { return };
        for (i, distance) in self.distances.iter_mut().enumerate() {
            *distance = keys[units[i]].signature.adjust(*distance, delta);
        }
        self.status = Status::Stale(child);
    }
}

pub(super) trait Summary {
    fn summary(&self, results: usize) -> Signature;
}

pub(super) struct Admission {
    pub(super) id: usize,
    pub(super) added: Option<Signature>,
    pub(super) summarized: bool,
}

impl Family {
    pub(super) fn admit<F, S: Summary>(
        &mut self,
        keys: &[ContextKey<F>],
        limit: usize,
        proposal: Signature,
        source: &S,
    ) -> Admission {
        let fresh = keys.len();
        if self.precise.len() < limit {
            self.precise.push(fresh);
            return Admission {
                id: fresh,
                added: Some(proposal),
                summarized: false,
            };
        }
        let summary = source.summary(proposal.results.len());
        if let Some(id) = self
            .precise
            .iter()
            .copied()
            .find(|&id| keys[id].signature == summary)
        {
            self.summary = Some(id);
            return Admission {
                id,
                added: None,
                summarized: true,
            };
        }
        self.summary = Some(fresh);
        Admission {
            id: fresh,
            added: Some(summary),
            summarized: true,
        }
    }
}

impl Binding {
    pub(super) fn resolve<T: Operands, S: Summary, F>(
        &mut self,
        call: &T,
        contract: Contract<'_>,
        family: &mut Family,
        keys: &[ContextKey<F>],
        limit: usize,
        source: &S,
    ) -> Option<Admission> {
        if matches!(self.status, Status::Current(_)) {
            return None;
        }
        let incomplete = match self.status {
            Status::Waiting(start) => missing(call, start),
            _ => None,
        };
        if let Some(position) = incomplete {
            self.status = Status::Waiting(position);
            return None;
        }
        let additions = &family.precise[self.distances.len()..];
        let proposed = (!additions.is_empty()).then(|| {
            let key = signature(call, contract);
            self.distances.extend(
                additions
                    .iter()
                    .map(|&id| key.distance(&keys[id].signature)),
            );
            key
        });
        let matched = self
            .distances
            .iter()
            .position(|&d| d == 0)
            .map(|i| family.precise[i]);
        let admission = match (matched, family.summary) {
            (Some(id), _) | (None, Some(id)) => Admission {
                id,
                added: None,
                summarized: matched.is_none(),
            },
            (None, None) => family.admit(
                keys,
                limit,
                proposed.unwrap_or_else(|| signature(call, contract)),
                source,
            ),
        };
        self.status = Status::Current(admission.id);
        Some(admission)
    }

    pub(super) fn refresh<F>(
        &mut self,
        port: Port,
        contract: Contract<'_>,
        before: ValueState,
        after: ValueState,
        family: &Family,
        keys: &[ContextKey<F>],
    ) -> Option<(usize, Demand)> {
        let change = port.change(contract, before, after);
        if let Some(delta) = change {
            self.observe(&family.precise, keys, delta);
        }
        match port {
            Port::Output(i) if before.demand() != after.demand() => Some((i, after.demand())),
            _ => None,
        }
    }
}

pub(super) trait Links {
    fn retire(&mut self, child: usize);

    fn listen(&mut self, child: usize);

    fn submit(&mut self, child: usize, position: usize);

    fn revisit(&mut self, position: usize);
}

pub(super) fn rewire<L: Links>(
    links: &mut L,
    prior: Option<usize>,
    next: Option<usize>,
    first: bool,
    arguments: usize,
    results: usize,
) {
    let changed = match next {
        Some(child) if prior != next => Some(child),
        _ => None,
    };
    if let Some(child) = changed {
        if let Some(prev) = prior {
            links.retire(prev);
        }
        links.listen(child);
        for i in 0..results {
            links.submit(child, i);
        }
    }
    if first || changed.is_some() {
        for i in 0..arguments {
            links.revisit(i);
        }
    }
}
