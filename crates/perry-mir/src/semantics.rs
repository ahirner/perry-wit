//! Primitive semantics shared by runtime capabilities and value/heap transfer.
use crate::{
    attrs::{ArrayKeys, ErrorKind},
    calls::{AsyncCallOp, AwaitOp, CallOp, ForwardOp, TimerOp},
    collections::{
        ArrayAtOp, ArrayExtendOp, ArrayGetOp, ArrayHoleOp, ArrayIsDenseOp, ArrayLenOp, ArrayNewOp,
        ArrayPresentOp, ArrayPushOp, ArraySetOp, ArrayStoreOp, ArrayTruncateOp,
        CallableEnvironmentOp, ConcatOp, ConcatReuseOp, ConcatSegmentsOp, InstallCallableMetaOp,
        JsonBoxOp, JsonUnboxOp, NativeJsonOp, StringConstOp, StringLenOp,
    },
    contracts::{Mutation, OperationKind, PrimitiveSemantics, Projection, Slot},
    control::ReturnOp,
    exceptions::{
        CatchOp, CaughtOp, ErrorNewOp, ExceptionReceiverOp, ExitOp, RaiseOp, RethrowOp,
        TypedExceptionOp,
    },
    foreign::{ForeignOp, Phase},
    globals::{GlobalInitializedOp, GlobalLoadOp, GlobalOp},
    heap::{AllocOp, FieldGetOp, FieldPresentOp, FieldSetOp},
    integers::BigIntConstOp,
    intrinsics::Allocation,
    intrinsics::{
        AsyncResultOp, IntrinsicOp, JsonCopyOp, JsonDecodeOp, JsonStringifyOp, PromiseCombinatorOp,
        PromisePendingOp, PromiseRejectedOp, PromiseResolvedOp, PromiseSettleOp, PromiseValueOp,
    },
    locals::{LoadOp, StoreOp, UndefOp},
    operators::{NegateOp, NotOp, TruthyOp},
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
use pliron::{
    builtin::attributes::StringAttr,
    context::{Context, Ptr},
    derive::op_interface_impl,
    op::Op,
    operation::Operation,
    r#type::Typed,
    value::Value,
};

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
                $effect || self.may_throw($ctx)
            }
        }
    )*)*)*};
}

primitive_semantics! { _ctx, _this;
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
        TruthyOp, NotOp => OperationKind::Unknown;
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
    (if value_union(_ctx, _this.get_operation()) { Allocation::None } else { Allocation::Atomic }, None, false) {
        VariantNewOp => OperationKind::VariantNew(payload_slot(_ctx, _this.get_operation(), _this.get_attr_perry_variant_tag(_ctx).as_deref()));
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
        NegateOp => OperationKind::Unknown;
    }
    (Allocation::None, None, true) {
        InstallCallableMetaOp => OperationKind::Unknown;
    }
    (Allocation::Conservative, None, false) {
        ErrorNewOp, TypedExceptionOp => OperationKind::Unknown;
    }
}

fn value_union(ctx: &Context, op: Ptr<Operation>) -> bool {
    op.deref(ctx)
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

fn payload_slot(ctx: &Context, op: Ptr<Operation>, tag: Option<&StringAttr>) -> Option<Slot> {
    let tag = tag?;
    let ty = op.deref(ctx).results().next()?.get_type(ctx);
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
        .map(|field| Slot(field.index))
}

// Every intrinsic permits a status boundary. The service and operands decide if it can throw.
#[op_interface_impl]
impl PrimitiveSemantics for IntrinsicOp {
    fn kind(&self, ctx: &Context) -> OperationKind {
        OperationKind::Intrinsic(self.intrinsic(ctx))
    }
    fn allocation(&self, ctx: &Context) -> Allocation {
        self.intrinsic(ctx).policy().allocation
    }
    fn exception(&self, _ctx: &Context) -> Option<ErrorKind> {
        Some(ErrorKind::Any)
    }
    fn may_throw(&self, ctx: &Context) -> bool {
        crate::literals::throws_at(self.intrinsic(ctx), ctx, self.get_operation())
    }
}
#[op_interface_impl]
impl pliron::opts::dce::SideEffects for IntrinsicOp {
    fn has_self_side_effects(&self, ctx: &Context) -> bool {
        self.intrinsic(ctx).policy().effect != crate::intrinsics::ServiceEffect::Pure
            || self.may_throw(ctx)
    }
}
