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
}

impl ArgumentDomain {
    pub(super) fn integer(self) -> Option<Integer> {
        match self {
            Self::Integer(integer) => Some(integer),
            Self::Original => None,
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
        kind: Argument,
        external: bool,
    ) -> (ValueFacts, Demand) {
        let demand = match (self, declared) {
            (Self::Original, _) => {
                value.domain = Fact::Original;
                Demand::Observed(None)
            }
            (_, Some(width)) if kind != Argument::BigInt => {
                value.range = value.domain.cast_range(value.range, width);
                value.domain = Fact::Integer(width);
                Demand::Truncated(Width::Fixed(width))
            }
            (Self::Integer(width), _) => {
                if value.domain == Fact::Literal {
                    let required = ValueFacts::numeric(Fact::Integer(width), Range::Bottom);
                    value.domain = value.joined_domain(required);
                }
                if declared.is_some() {
                    Demand::Observed(Some(Width::Fixed(width)))
                } else {
                    Demand::Truncated(Width::Fixed(width))
                }
            }
            (Self::Inferred, _) if external => Demand::Observed(None),
            (Self::Inferred, _) => Demand::None,
        };
        (value, demand)
    }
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
        let demanded = state.demand().register();
        match (facts.domain, facts.range, kind) {
            (_, _, Promise | Optional) => None,
            (Fact::Literal, Range::Bounds(held), BigInt) => {
                held.register(demanded.unwrap_or(Integer::I64))
            }
            (Fact::Literal, Range::Bounds(held), Number) => {
                held.include(demanded.unwrap_or(Integer::I32))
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
