//! Primitive semantics shared by runtime capabilities and value/heap transfer.
use crate::{
    attrs::{ArrayKeys, BinaryKind, ErrorKind},
    calls::{AsyncCallOp, AwaitOp, CallOp, ForwardOp, TimerOp},
    collections::{
        ArrayAtOp, ArrayExtendOp, ArrayGetOp, ArrayHoleOp, ArrayIsDenseOp, ArrayLenOp, ArrayNewOp,
        ArrayPresentOp, ArrayPushOp, ArraySetOp, ArrayStoreOp, ArrayTruncateOp,
        CallableEnvironmentOp, ConcatOp, ConcatReuseOp, ConcatSegmentsOp, InstallCallableMetaOp,
        JsonBoxOp, JsonUnboxOp, NativeJsonOp, StringConstOp, StringLenOp,
    },
    control::ReturnOp,
    effects::{Allocation, Mutation},
    exceptions::{
        CatchOp, CaughtOp, ErrorNewOp, ExceptionReceiverOp, ExitOp, RaiseOp, RethrowOp,
        TypedExceptionOp,
    },
    foreign::{ForeignOp, Phase},
    globals::{GlobalInitializedOp, GlobalLoadOp, GlobalOp},
    heap::{AllocOp, FieldGetOp, FieldPresentOp, FieldSetOp},
    integers::BigIntConstOp,
    intrinsics::{
        AsyncResultOp, BuiltinContract, Combinator, Intrinsic, IntrinsicOp, JsonCopyOp,
        JsonDecodeOp, JsonStringifyOp, PromiseCombinatorOp, PromisePendingOp, PromiseRejectedOp,
        PromiseResolvedOp, PromiseSettleOp, PromiseValueOp,
    },
    locals::{LoadOp, StoreOp, UndefOp},
    optional::{
        IsAbsentOp, NullOp, OmittedOp, OptionalCastOp, ToNumberOp, ToStringOp, UndefinedOp,
        UnwrapOp, WrapOp,
    },
    regex::RegexConstOp,
    scalar::{BinaryOp, CompareOp, NumericCastOp},
    types::{BigIntType, RecordType},
    variants::{VariantNewOp, VariantPayloadOp, VariantTagOp},
    views::AggregateViewOp,
};
use perry_abi::layout::range::Precision;
use pliron::{
    builtin::{attributes::StringAttr, op_interfaces::BranchOpInterface},
    context::{Context, Ptr},
    derive::{op_interface, op_interface_impl},
    op::{Op, op_cast},
    operation::Operation,
    result::Result,
    r#type::Typed,
    value::Value,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Slot(usize);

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

macro_rules! primitive_semantics {
    ($ctx:ident, $this:ident; $(($allocation:expr, $exception:expr, $effect:expr) {
        $($($op:ty),+ => $kind:expr;)*
    })*) => {$($($(
        #[op_interface_impl]
        impl PrimitiveSemantics for $op {
            fn kind(&self, $ctx: &Context) -> OperationKind {
                let $this = self;
                $kind
            }
            fn allocation(&self, $ctx: &Context) -> Allocation {
                let $this = self;
                $allocation
            }
            fn exception(&self, $ctx: &Context) -> Option<ErrorKind> {
                let $this = self;
                $exception
            }
        }
        #[op_interface_impl]
        impl pliron::opts::dce::SideEffects for $op {
            /// Throwing is a side effect, so dead-code elimination keeps an op that may throw.
            fn has_self_side_effects(&self, $ctx: &Context) -> bool {
                let $this = self;
                $effect || crate::may_throw($ctx, self.get_operation())
            }
        }
    )*)*)*};
}

primitive_semantics! { _ctx, _this;
    // Every intrinsic supports a status boundary; the service policy decides whether it throws.
    (
        _this.intrinsic(_ctx).policy().allocation,
        Some(ErrorKind::Any),
        _this.intrinsic(_ctx).policy().effect != crate::intrinsics::ServiceEffect::Pure
    ) {
        IntrinsicOp => OperationKind::Intrinsic(_this.intrinsic(_ctx));
    }
    (Allocation::None, Some(ErrorKind::Any), true) {
        CallOp => OperationKind::Call { asynchronous: false };
        AwaitOp => OperationKind::Await;
        ForwardOp => OperationKind::Await;
        RethrowOp => OperationKind::Unknown;
    }
    (Allocation::None, None, true) {
        AsyncCallOp => OperationKind::Call { asynchronous: true };
        ArrayTruncateOp => OperationKind::Mutate(Mutation::Truncate);
        ArrayStoreOp => OperationKind::Mutate(Mutation::InBoundsElement);
        StoreOp => OperationKind::Mutate(Mutation::Local);
        ReturnOp => OperationKind::Return;
        CaughtOp, ExitOp => OperationKind::Unknown;
    }
    (Allocation::Conservative, Some(ErrorKind::TypeError), true) {
        ForeignOp => OperationKind::Foreign(_this.phase(_ctx));
        crate::ResourceOp => OperationKind::Foreign(Phase::Call);
        JsonStringifyOp => OperationKind::Stringify;
    }
    (Allocation::Conservative, None, true) {
        TimerOp => OperationKind::Timer;
        PromiseResolvedOp => OperationKind::Resolved;
        PromiseRejectedOp => OperationKind::Rejected;
        PromisePendingOp => OperationKind::PromisePending;
        PromiseSettleOp => OperationKind::PromiseSettle(_this.kind(_ctx));
        PromiseCombinatorOp => OperationKind::Combine(_this.combinator(_ctx));
        RaiseOp => OperationKind::Raise;
        CatchOp => OperationKind::Unknown;
    }
    (Allocation::None, None, false) {
        AsyncResultOp => OperationKind::Unknown;
        PromiseValueOp => OperationKind::PromiseValue;
        AggregateViewOp => OperationKind::Alias;
        WrapOp => OperationKind::Project(Projection::Wrap);
        ToNumberOp => OperationKind::Project(Projection::ToNumber);
        FieldGetOp => field_slot(_ctx, _this.get_operation().deref(_ctx).get_operand(0), _this.get_attr_perry_get_field(_ctx).as_deref())
            .map_or(OperationKind::Unknown, |slot| OperationKind::Project(Projection::Field(slot)));
        ArrayGetOp => OperationKind::Project(Projection::Element { optional: true });
        ArrayAtOp => OperationKind::Project(Projection::Element { optional: false });
        ArrayLenOp => OperationKind::ArrayLength;
        StringLenOp => OperationKind::StringLength;
        UndefinedOp, OmittedOp, NullOp => OperationKind::Absent(Self::MARKER);
        ArrayPresentOp => OperationKind::PresenceTest { element: true };
        FieldPresentOp, ArrayIsDenseOp, IsAbsentOp => OperationKind::PresenceTest { element: false };
        CompareOp => OperationKind::Compare;
        LoadOp => OperationKind::Load;
        RegexConstOp => OperationKind::Regex(_this.literal(_ctx));
        BigIntConstOp, ExceptionReceiverOp, GlobalInitializedOp, GlobalOp,
        CallableEnvironmentOp, StringConstOp, ToStringOp, UndefOp => OperationKind::Unknown;
        VariantTagOp => OperationKind::VariantTag;
    }
    (Allocation::None, Some(ErrorKind::TypeError), true) {
        OptionalCastOp => OperationKind::Project(Projection::Cast);
        VariantPayloadOp => OperationKind::VariantPayload;
    }
    (Allocation::None, _this.get_attr_perry_proven_present(_ctx).is_none().then_some(ErrorKind::TypeError), false) {
        UnwrapOp => OperationKind::Project(Projection::Present);
    }
    (Allocation::None, _this.get_attr_perry_initialized(_ctx).is_none().then_some(ErrorKind::ReferenceError), false) {
        GlobalLoadOp => OperationKind::GlobalLoad;
    }
    (Allocation::Atomic, None, false) {
        AllocOp => OperationKind::Allocate { array: false };
        ArrayNewOp => OperationKind::Allocate { array: true };
        ConcatOp => OperationKind::Concat { depth: 1 };
        ConcatSegmentsOp => OperationKind::Concat { depth: 2 };
        NativeJsonOp => OperationKind::Unknown;
    }
    (if value_union(_ctx, _this) { Allocation::None } else { Allocation::Atomic }, None, false) {
        VariantNewOp => OperationKind::VariantNew(payload_slot(_ctx, _this));
    }
    (if _this.boxing(_ctx) == crate::JsonBoxing::Runtime { Allocation::Atomic } else { Allocation::None }, None, false) {
        JsonBoxOp => OperationKind::Unknown;
    }
    (if _this.updates_order(_ctx) { Allocation::Atomic } else { Allocation::None }, None, true) {
        FieldSetOp => field_slot(_ctx, _this.get_operation().deref(_ctx).get_operand(0), _this.get_attr_perry_set_field(_ctx).as_deref())
            .map_or(OperationKind::Unknown, |slot| OperationKind::Mutate(Mutation::Field { slot }));
    }
    (Allocation::Atomic, refusal(_this.keys(_ctx)), true) {
        ArraySetOp => OperationKind::Mutate(Mutation::Element { index: Some(1) });
    }
    (Allocation::Atomic, None, true) {
        ArrayHoleOp => OperationKind::Mutate(Mutation::Hole);
        ArrayPushOp => OperationKind::Mutate(Mutation::Element { index: None });
        ArrayExtendOp => OperationKind::Mutate(Mutation::Extend);
        ConcatReuseOp => OperationKind::Concat { depth: 1 };
    }
    (Allocation::Atomic, Some(ErrorKind::Any), true) {
        JsonCopyOp, JsonDecodeOp => OperationKind::JsonDecode;
    }
    (Allocation::None, Some(ErrorKind::TypeError), true) {
        JsonUnboxOp => OperationKind::JsonUnbox;
    }
    (if bigint_result(_ctx, _this) { Allocation::Atomic } else { Allocation::None }, None, false) {
        NumericCastOp => OperationKind::NumericCast;
    }
    (if bigint_result(_ctx, _this) { Allocation::Atomic } else { Allocation::None },
    if bigint_result(_ctx, _this) { Some(ErrorKind::RangeError) } else { None }, false) {
        BinaryOp => OperationKind::Binary { op: _this.kind(_ctx), bigint: bigint_result(_ctx, _this) };
    }
    (Allocation::None, None, true) {
        InstallCallableMetaOp => OperationKind::Unknown;
    }
    (Allocation::Conservative, None, false) {
        ErrorNewOp, TypedExceptionOp => OperationKind::Unknown;
    }
}

fn value_union(ctx: &Context, op: &VariantNewOp) -> bool {
    op.get_operation()
        .deref(ctx)
        .get_result(0)
        .get_type(ctx)
        .deref(ctx)
        .is::<crate::ValueUnionType>()
}

fn bigint_result(ctx: &Context, op: &impl Op) -> bool {
    op.get_operation()
        .deref(ctx)
        .get_result(0)
        .get_type(ctx)
        .deref(ctx)
        .is::<BigIntType>()
}

fn refusal(keys: ArrayKeys) -> Option<ErrorKind> {
    match keys {
        ArrayKeys::Elements => None,
        ArrayKeys::Indices => Some(ErrorKind::RangeError),
        ArrayKeys::Numbers => Some(ErrorKind::Any),
    }
}

fn payload_slot(ctx: &Context, op: &VariantNewOp) -> Option<Slot> {
    let tag = op.get_attr_perry_variant_tag(ctx)?;
    let ty = op
        .get_operation()
        .deref(ctx)
        .results()
        .next()?
        .get_type(ctx);
    crate::VariantType::of(ctx, ty)
        .ok()?
        .payloads()
        .position(|(name, _)| name == tag.as_str())
        .map(Slot)
}

fn field_slot(ctx: &Context, record: Value, field: Option<&StringAttr>) -> Option<Slot> {
    record
        .get_type(ctx)
        .deref(ctx)
        .downcast_ref::<RecordType>()?
        .field(field?.as_str())
        .map(|(slot, _)| Slot(slot))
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
