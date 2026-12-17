use super::{ArgumentDomain, Demand, Fact, Integer, Range, ResultDomain, ValueState};

/// The declared WIT integer domain at `position`, if the signature has one there.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==requested(domains@,position)))]
pub(super) fn declared(domains: &[Option<Integer>], position: usize) -> Option<Integer> {
    if position < domains.len() {
        domains[position]
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Argument {
    Number,
    BigInt,
    Optional,
    Promise,
}

impl Argument {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.compatible(value, asynchronous, fixed, out)))]
    fn project(
        self,
        value: ValueState,
        asynchronous: bool,
        fixed: Option<Integer>,
    ) -> ArgumentDomain {
        if let Some(integer) = fixed {
            return ArgumentDomain::Integer(integer);
        }
        let fact = value.facts().domain;
        if !asynchronous
            && !matches!(self, Self::Promise)
            && (fact == Fact::Numeric
                || (matches!(self, Self::Optional) && fact.needs_lossless_64()))
        {
            return ArgumentDomain::Numeric;
        }
        if matches!(self, Self::Promise | Self::Optional) {
            return ArgumentDomain::Original;
        }
        match fact {
            Fact::Integer(integer) => ArgumentDomain::Integer(integer),
            Fact::Literal => {
                let Range::Bounds(interval) = value.facts().range else {
                    return ArgumentDomain::Original;
                };
                let base = if matches!(self, Self::BigInt) {
                    Integer::I64
                } else {
                    Integer::I32
                };
                match interval.include(value.demand().register().unwrap_or(base)) {
                    Some(i) => ArgumentDomain::Integer(i),
                    None => ArgumentDomain::Original,
                }
            }
            _ => ArgumentDomain::Original,
        }
    }
}

impl Demand {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==self.expects(asynchronous,fixed)))]
    fn result(self, asynchronous: bool, fixed: Option<Integer>) -> ResultDomain {
        if asynchronous && self == Self::Original {
            ResultDomain::Original
        } else if let Some(integer) = fixed {
            ResultDomain::Integer(integer)
        } else if matches!(self, Self::Observed(_)) {
            ResultDomain::Inferred
        } else {
            match self.register() {
                Some(i) => ResultDomain::Integer(i),
                None => ResultDomain::Inferred,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Port {
    Local,
    Input(usize, Argument),
    Output(usize),
}

#[derive(Clone, Copy)]
pub(super) struct Contract<'a> {
    pub(super) args: &'a [Option<Integer>],
    pub(super) results: &'a [Option<Integer>],
    pub(super) asynchronous: bool,
}

impl Contract<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures self.accepts(position,kind,state,out),
    ))]
    pub(super) fn input(
        self,
        position: usize,
        kind: Argument,
        state: ValueState,
    ) -> ArgumentDomain {
        kind.project(state, self.asynchronous, declared(self.args, position))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out==self.requires_result(position,demand),
    ))]
    pub(super) fn output(self, position: usize, demand: Demand) -> ResultDomain {
        demand.result(self.asynchronous, declared(self.results, position))
    }
}

impl Port {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures self.forwards(change,out)))]
    pub(super) fn argument(self, change: Option<(ValueState, ValueState)>) -> Option<usize> {
        let Self::Input(i, _) = self else { return None };
        match change {
            Some((a, b)) if a.facts().parameter() == b.facts().parameter() => None,
            _ => Some(i),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures self.step(contract,before,after,out),
    ))]
    pub(super) fn change(
        self,
        contract: Contract<'_>,
        before: ValueState,
        after: ValueState,
    ) -> Option<Delta> {
        match self {
            Self::Local => None,
            Self::Input(position, kind) => {
                let old = contract.input(position, kind, before);
                let new = contract.input(position, kind, after);
                if old == new {
                    None
                } else {
                    Some(Delta::Input(position, old, new))
                }
            }
            Self::Output(position) => {
                let old = contract.output(position, before.demand());
                let new = contract.output(position, after.demand());
                if old == new {
                    None
                } else {
                    Some(Delta::Output(position, old, new))
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Delta {
    Input(usize, ArgumentDomain, ArgumentDomain),
    Output(usize, ResultDomain, ResultDomain),
}
