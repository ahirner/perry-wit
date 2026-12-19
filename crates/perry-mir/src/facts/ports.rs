use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Argument {
    Number,
    BigInt,
    Optional,
    Promise,
}

impl Argument {
    pub(super) fn of(ctx: &Context, value: Value) -> Self {
        let ty = value.get_type(ctx);
        let ty = ty.deref(ctx);
        if ty.is::<PromiseType>() {
            Self::Promise
        } else if ty.is::<crate::types::OptionalType>() {
            Self::Optional
        } else if ty.is::<crate::types::BigIntType>() {
            Self::BigInt
        } else {
            Self::Number
        }
    }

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
            && fact.needs_numeric(!matches!(self, Self::Optional))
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
    fn result(self, asynchronous: bool, fixed: Option<Integer>) -> ResultDomain {
        if asynchronous && self == Self::Original {
            ResultDomain::Original
        } else if let Some(integer) = fixed {
            ResultDomain::Integer(integer)
        } else if matches!(self, Self::Observed(_)) {
            ResultDomain::Inferred
        } else {
            self.register().into()
        }
    }
}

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
    pub(super) fn input(
        self,
        position: usize,
        kind: Argument,
        state: ValueState,
    ) -> ArgumentDomain {
        kind.project(state, self.asynchronous, declared(self.args, position))
    }

    pub(super) fn output(self, position: usize, demand: Demand) -> ResultDomain {
        demand.result(self.asynchronous, declared(self.results, position))
    }
}

impl Port {
    pub(super) fn argument(self, change: Option<(ValueState, ValueState)>) -> Option<usize> {
        let Self::Input(i, _) = self else { return None };
        match change {
            Some((a, b)) if a.facts().parameter() == b.facts().parameter() => None,
            _ => Some(i),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Dependency {
    pub(super) constraint: usize,
    pub(super) port: Port,
}
