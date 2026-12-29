//! Primitive semantics shared by runtime capabilities and value/heap transfer.
use crate::{
    attrs::ErrorKind,
    calls::{AsyncCallOp, AwaitOp, CallOp, ForwardOp, TimerOp},
    collections::{
        ArrayAtOp, ArrayExtendOp, ArrayGetOp, ArrayHoleOp, ArrayIsDenseOp, ArrayLenOp, ArrayNewOp,
        ArrayPresentOp, ArrayPushOp, ArraySetOp, ArrayStoreOp, ArrayTruncateOp,
        CallableEnvironmentOp, ConcatOp, ConcatReuseOp, ConcatSegmentsOp, InstallCallableMetaOp,
        JsonBoxOp, NativeJsonOp, StringConstOp, StringLenOp,
    },
    control::ReturnOp,
    exceptions::{
        CatchOp, CaughtOp, ErrorNewOp, ExceptionReceiverOp, ExitOp, RaiseOp, RethrowOp,
        TypedExceptionOp, UnreachableOp,
    },
    foreign::{ForeignOp, Phase},
    globals::{GlobalInitializedOp, GlobalLoadOp, GlobalOp, RequireInitializedOp},
    heap::{AllocOp, FieldGetOp, FieldPresentOp, FieldSetOp},
    integers::BigIntConstOp,
    intrinsics::{
        AsyncResultOp, IntrinsicOp, JsonCopyOp, JsonDecodeOp, JsonStringifyOp, PromiseCombinatorOp,
        PromisePendingOp, PromiseRejectedOp, PromiseResolvedOp, PromiseSettleOp, PromiseValueOp,
        WitResultOp,
    },
    locals::{LoadOp, StoreOp, UndefOp},
    optional::{
        IsAbsentOp, NullOp, OmittedOp, OptionalCastOp, OptionalMapOp, ToNumberOp, ToStringOp,
        UndefinedOp, UnwrapOp, WrapOp,
    },
    regex::RegexConstOp,
    scalar::{BinaryOp, CompareOp, NumericCastOp},
    types::{BigIntType, RecordType},
    variants::{VariantNewOp, VariantPayloadOp, VariantTagOp},
    views::AggregateViewOp,
};
use pliron::{
    builtin::attributes::StringAttr, context::Context, derive::op_interface_impl, op::Op,
    r#type::Typed, value::Value,
};

use crate::{
    Allocation,
    semantics::{Mutation, OperationKind, PrimitiveSemantics, Projection, Slot},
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
        CaughtOp, ExitOp, UnreachableOp => OperationKind::Unknown;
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
        FieldPresentOp, ArrayPresentOp, ArrayIsDenseOp, IsAbsentOp => OperationKind::PresenceTest;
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
    (Allocation::None, Some(ErrorKind::ReferenceError), false) {
        RequireInitializedOp => OperationKind::Unknown;
    }
    (Allocation::Atomic, None, false) {
        AllocOp => OperationKind::Allocate { array: false };
        ArrayNewOp => OperationKind::Allocate { array: true };
        ConcatOp => OperationKind::Concat { depth: 1 };
        ConcatSegmentsOp => OperationKind::Concat { depth: 2 };
        NativeJsonOp => OperationKind::Unknown;
        VariantNewOp => OperationKind::VariantNew(_this.payload_slot(_ctx));
    }
    (if _this.boxing(_ctx) == crate::JsonBoxing::Runtime { Allocation::Atomic } else { Allocation::None }, None, false) {
        JsonBoxOp => OperationKind::Unknown;
    }
    (if _this.updates_order(_ctx) { Allocation::Atomic } else { Allocation::None }, None, true) {
        FieldSetOp => field_slot(_ctx, _this.get_operation().deref(_ctx).get_operand(0), _this.get_attr_perry_set_field(_ctx).as_deref())
            .map_or(OperationKind::Unknown, |slot| OperationKind::Mutate(Mutation::Field { slot }));
    }
    (Allocation::Atomic, Some(ErrorKind::RangeError), true) {
        ArraySetOp => OperationKind::Mutate(Mutation::Element { index: Some(1) });
    }
    (Allocation::Atomic, None, true) {
        ArrayHoleOp => OperationKind::Mutate(Mutation::Hole);
        ArrayPushOp => OperationKind::Mutate(Mutation::Element { index: None });
        ArrayExtendOp => OperationKind::Mutate(Mutation::Extend);
        ConcatReuseOp => OperationKind::Concat { depth: 1 };
    }
    (Allocation::Atomic, None, false) {
        OptionalMapOp => OperationKind::Unknown;
    }
    (Allocation::Atomic, Some(ErrorKind::Any), true) {
        JsonCopyOp, JsonDecodeOp, WitResultOp => OperationKind::JsonDecode;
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

fn bigint_result(ctx: &Context, op: &impl Op) -> bool {
    op.get_operation()
        .deref(ctx)
        .get_result(0)
        .get_type(ctx)
        .deref(ctx)
        .is::<BigIntType>()
}

impl VariantNewOp {
    fn payload_slot(&self, ctx: &Context) -> Option<Slot> {
        let tag = self.get_attr_perry_variant_tag(ctx)?;
        let ty = self
            .get_operation()
            .deref(ctx)
            .results()
            .next()?
            .get_type(ctx);
        crate::variant_layout(ctx, ty)
            .ok()?
            .payloads()
            .position(|(name, _)| name == tag.as_str())
            .map(Slot)
    }
}

fn field_slot(ctx: &Context, record: Value, field: Option<&StringAttr>) -> Option<Slot> {
    record
        .get_type(ctx)
        .deref(ctx)
        .downcast_ref::<RecordType>()?
        .field(field?.as_str())
        .map(|(slot, _)| Slot(slot))
}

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
        let service = self.intrinsic(ctx);
        // A live function retains its environment. A dead one has no observable allocation.
        (service != crate::Intrinsic::JsonClosure
            && service.policy().effect != crate::intrinsics::ServiceEffect::Pure)
            || self.may_throw(ctx)
    }
}
