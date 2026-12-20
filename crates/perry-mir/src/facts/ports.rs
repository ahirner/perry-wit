use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ResultDomain {
    Inferred,
    Integer(Integer),
    /// Escaping promises keep their declared payload representation, while their callees may
    /// still specialize arithmetic using known argument domains.
    Original,
}

/// Each context argument has exactly one representation constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ArgumentDomain {
    Original,
    Integer(Integer),
    Numeric,
}

impl ArgumentDomain {
    pub(super) fn integer(self) -> Option<Integer> {
        match self {
            Self::Integer(integer) => Some(integer),
            Self::Original | Self::Numeric => None,
        }
    }
}

impl From<Option<Integer>> for ArgumentDomain {
    fn from(integer: Option<Integer>) -> Self {
        integer.map_or(Self::Original, Self::Integer)
    }
}

impl ResultDomain {
    pub(super) fn declared(width: Option<Integer>, preserve: bool) -> Self {
        match width {
            Some(i) => Self::Integer(i),
            None if preserve => Self::Original,
            None => Self::Inferred,
        }
    }

    pub(super) fn return_value(
        self,
        mut value: ValueFacts,
        declared: Option<Integer>,
        external: bool,
    ) -> (ValueFacts, Demand) {
        let demand = match (self, declared) {
            (Self::Original, _) => {
                value.domain = Fact::Original;
                Demand::Observed(None)
            }
            (_, Some(width)) => {
                value.range = value.domain.cast_range(value.range, width);
                value.domain = Fact::Integer(width);
                Demand::Truncated(Width::Fixed(width))
            }
            (Self::Integer(width), None) => {
                if value.domain == Fact::Literal {
                    let declared = ValueFacts::numeric(Fact::Integer(width), Range::Bottom);
                    value.domain = value.joined_domain(declared);
                }
                Demand::Truncated(Width::Fixed(width))
            }
            (Self::Inferred, None) if external => Demand::Observed(None),
            (Self::Inferred, None) => Demand::None,
        };
        (value, demand)
    }
}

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
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Port {
    Operand,
    JoinedPromise,
    Demand,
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
        use Argument::*;
        if let Some(width) = declared(self.args, position) {
            return ArgumentDomain::Integer(width);
        }
        let facts = state.facts();
        if !self.asynchronous && kind != Promise && facts.domain.needs_numeric(kind != Optional) {
            return ArgumentDomain::Numeric;
        }
        let base = match kind {
            Promise | Optional => return ArgumentDomain::Original,
            BigInt => Integer::I64,
            Number => Integer::I32,
        };
        match (facts.domain, facts.range) {
            (Fact::Literal, Range::Bounds(interval)) => {
                interval.include(state.demand().register().unwrap_or(base))
            }
            _ => facts.domain.integer(),
        }
        .into()
    }

    pub(super) fn output(self, position: usize, demand: Demand) -> ResultDomain {
        if self.asynchronous && demand == Demand::Original {
            return ResultDomain::Original;
        }
        let width = declared(self.results, position).or_else(|| match demand {
            Demand::Observed(_) => None,
            _ => demand.register(),
        });
        ResultDomain::declared(width, false)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Dependency {
    pub(super) constraint: usize,
    pub(super) port: Port,
}
