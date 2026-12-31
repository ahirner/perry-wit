//! Operation contracts shared by transfer functions, optimizations and effect analysis.
use crate::{
    attrs::{BinaryKind, ErrorKind},
    foreign::Phase,
    intrinsics::{Allocation, BuiltinContract, Combinator, Intrinsic},
};
use perry_abi::layout::range::Precision;
use pliron::{
    builtin::op_interfaces::BranchOpInterface,
    context::{Context, Ptr},
    derive::op_interface,
    op::{Op, op_cast},
    operation::Operation,
    result::Result,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Slot(pub(crate) usize);

impl Slot {
    pub(crate) const FIRST: Self = Self(0);
    pub(crate) fn index(self) -> usize {
        self.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Projection {
    Field(Slot),
    Element { optional: bool },
    Present,
    ToNumber,
    Wrap,
    Cast,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum OperationKind {
    Intrinsic(Intrinsic),
    Call { asynchronous: bool },
    Await,
    PromiseValue,
    Timer,
    Foreign(Phase),
    Mutate(Mutation),
    Allocate { array: bool },
    VariantNew(Option<Slot>),
    VariantPayload,
    VariantTag,
    Project(Projection),
    ArrayLength,
    StringLength,
    Combine(Combinator),
    Concat { depth: u8 },
    Alias,
    Resolved,
    Rejected,
    PromisePending,
    PromiseSettle(crate::SettleKind),
    Return,
    Raise,
    Stringify,
    JsonDecode,
    JsonUnbox,
    NumericCast,
    Binary { op: BinaryKind, bigint: bool },
    Compare,
    Branch,
    PresenceTest { element: bool },
    Load,
    GlobalLoad,
    Unknown,
    Absent(crate::Absent),
    Regex(crate::regex::RegexLiteral),
}

impl OperationKind {
    pub(crate) fn classify(ctx: &Context, op: Ptr<Operation>) -> Self {
        let dynamic = Operation::get_op_dyn(op, ctx);
        if let Some(semantics) = op_cast::<dyn PrimitiveSemantics>(&*dynamic) {
            semantics.kind(ctx)
        } else if op_cast::<dyn BranchOpInterface>(&*dynamic).is_some() {
            Self::Branch
        } else {
            Self::Unknown
        }
    }

    pub(crate) fn integer_arithmetic(self) -> Option<(BinaryKind, bool)> {
        match self {
            Self::Binary { op, bigint }
                if bigint || op.operator().yields_integers(Precision::Double) =>
            {
                Some((op, bigint))
            }
            _ => None,
        }
    }

    pub(crate) fn promise_payload(self) -> Option<usize> {
        match self {
            Self::Resolved => Some(0),
            Self::Timer => Some(1),
            _ => None,
        }
    }
}

#[op_interface]
pub(crate) trait PrimitiveSemantics {
    fn kind(&self, ctx: &Context) -> OperationKind;
    fn allocation(&self, ctx: &Context) -> Allocation;
    fn exception(&self, ctx: &Context) -> Option<ErrorKind>;

    fn may_throw(&self, ctx: &Context) -> bool {
        self.exception(ctx).is_some()
    }

    fn verify(_op: &dyn Op, _ctx: &Context) -> Result<()>
    where
        Self: Sized,
    {
        Ok(())
    }
}

pub(crate) fn exception(ctx: &Context, op: Ptr<Operation>) -> Option<ErrorKind> {
    op_cast::<dyn PrimitiveSemantics>(Operation::get_op_dyn(op, ctx).as_ref())?.exception(ctx)
}

/// Explicit storage mutations. Operand zero is the destination.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mutation {
    Field { slot: Slot },
    Element { index: Option<usize> },
    InBoundsElement,
    Hole,
    Extend,
    Truncate,
    Local,
}

impl Mutation {
    pub(crate) fn stored_operand(self) -> Option<usize> {
        match self {
            Self::Element { index: Some(_) } | Self::InBoundsElement => Some(2),
            Self::Truncate | Self::Hole => None,
            _ => Some(1),
        }
    }
}
impl OperationKind {
    pub(crate) fn promise_input(self) -> Option<(usize, bool)> {
        match self {
            Self::Await | Self::PromiseValue => Some((0, true)),
            other => Some((other.promise_payload()?, false)),
        }
    }

    pub(crate) fn reads_demand(self) -> bool {
        use BuiltinContract::{Abs, IntegerIdentity, Max, Min};
        self.promise_input().is_some()
            || self.integer_arithmetic().is_some()
            || matches!(self, Self::Call { .. })
            || matches!(self, Self::Intrinsic(i)
                if matches!(i.policy().numeric, Some(IntegerIdentity | Min | Max | Abs)))
    }

    pub(crate) fn element_index(self) -> Option<usize> {
        match self {
            Self::Project(Projection::Element { .. }) | Self::PresenceTest { element: true } => {
                Some(1)
            }
            Self::Mutate(Mutation::Element { index }) => index,
            _ => None,
        }
    }

    /// The operand whose storage result 0 refers to.
    pub(crate) fn aliased_operand(self) -> Option<usize> {
        match self {
            Self::Alias
            | Self::Await
            | Self::PromiseValue
            | Self::Project(Projection::Wrap | Projection::Cast | Projection::Present) => Some(0),
            _ => self.promise_payload(),
        }
    }
}
/// Whether the operation contract permits throwing, including the selected intrinsic.
pub fn may_throw(ctx: &Context, op: Ptr<Operation>) -> bool {
    op_cast::<dyn PrimitiveSemantics>(Operation::get_op_dyn(op, ctx).as_ref())
        .is_some_and(|s| s.may_throw(ctx))
}
