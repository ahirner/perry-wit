//! Host and runtime services with fixed signatures (`perry.intrinsic`).
//!
//! The builder recognizes the standard API (`console.log`, `Math.floor`, string methods,
//! `Uint8Array`, `JSON`, `Date`, and related built-ins) and emits one op per service, named by
//! [Intrinsic]. Codegen maps each intrinsic to Wasm instructions or a runtime function and
//! verifies that the WIT world imports the required host interfaces. Services that may throw
//! report their exception contract through [Intrinsic::throws] and [may_throw].
use crate::operation_schema::op_schema;
use crate::signatures::{Accepts, OutputContract, ResultType, Signature, Ty, TypePattern};
use crate::types::{ArrayType, ExceptionType, JsonType, OptionalType, StringType};
use pliron::{
    builtin::{attributes::UnitAttr, types::IntegerType},
    common_traits::Verify,
    context::{Context, Ptr},
    derive::pliron_attr,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    value::Value,
};

mod catalog;
mod promises;
pub use promises::{
    Combinator, PromiseCombinatorOp, PromisePendingOp, PromiseRejectedOp, PromiseResolvedOp,
    PromiseSettleOp, PromiseValueOp, SettleKind, SettledField, SettledFieldOp,
};

/// Operand kinds: a value kind, or an aggregate kind that names no single MIR type and so
/// cannot be a result ([Ty] has no such kind).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Operand {
    Value(Ty),
    /// Records and tagged unions retaining their original JSON graph.
    Aggregate,
    TypedArray,
    Reference,
}

impl TypePattern for Operand {
    fn accepts_type(self, ctx: &Context, ty: TypeHandle) -> bool {
        match self {
            Operand::Value(kind) => kind.matches(ctx, ty),
            Operand::TypedArray => crate::ValueKind::of(ctx, ty)
                .and_then(crate::ValueKind::typed_array)
                .is_some(),
            Operand::Reference => crate::types::is_reference(ctx, ty),
            Operand::Aggregate => {
                let deref = ty.deref(ctx);
                deref.is::<crate::types::RecordType>() || deref.is::<crate::types::VariantType>()
            }
        }
    }
}

/// Native operations on a typed array's numeric elements.
pub struct TypedArrayOps {
    pub get: Intrinsic,
    pub set: Intrinsic,
    pub length: Intrinsic,
    pub iter_length: Intrinsic,
    subarray: Intrinsic,
    copy: Intrinsic,
    fill: Intrinsic,
    set_from: Intrinsic,
    join: Intrinsic,
}

impl TypedArrayOps {
    /// The physical operation corresponding to a boxed typed-array intrinsic.
    pub fn overload(boxed: Intrinsic) -> Option<fn(&Self) -> Intrinsic> {
        use Intrinsic::*;
        Some(match boxed {
            JsonTypedArrayBytes => |_| TypedArrayBytes,
            JsonTypedArrayLength => |ops| ops.length,
            JsonTypedArrayCheckedLength => |ops| ops.iter_length,
            JsonTypedArraySubarray => |ops| ops.subarray,
            JsonTypedArrayCopy => |ops| ops.copy,
            JsonTypedArrayFill => |ops| ops.fill,
            JsonTypedArraySetFrom => |ops| ops.set_from,
            JsonTypedArrayJoin => |ops| ops.join,
            _ => return None,
        })
    }
}

impl crate::ValueKind {
    pub fn typed_array(self) -> Option<&'static TypedArrayOps> {
        use Intrinsic::*;
        Some(match self {
            Self::Bytes => &TypedArrayOps {
                get: BytesGet,
                set: BytesSet,
                length: BytesLength,
                iter_length: BytesCheckedLength,
                subarray: BytesSubarray,
                copy: BytesCopy,
                fill: BytesFill,
                set_from: BytesSetFrom,
                join: BytesJoin,
            },
            Self::Int32Array => &TypedArrayOps {
                get: Int32ArrayGet,
                set: Int32ArraySet,
                length: Int32ArrayLength,
                iter_length: Int32ArrayCheckedLength,
                subarray: Int32ArraySubarray,
                copy: Int32ArrayCopy,
                fill: Int32ArrayFill,
                set_from: Int32ArraySetFrom,
                join: Int32ArrayJoin,
            },
            _ => return None,
        })
    }
}

/// The [Operand] an `intrinsics!` operand name denotes.
macro_rules! operand {
    (Reference) => {
        Operand::Reference
    };
    (TypedArray) => {
        Operand::TypedArray
    };
    (Aggregate) => {
        Operand::Aggregate
    };
    ($kind:ident) => {
        Operand::Value(Ty::$kind)
    };
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ServiceEffect {
    Pure,
    Effectful,
    Throws,
}

pub(crate) struct IntrinsicPolicy {
    pub effect: ServiceEffect,
    pub allocation: crate::effects::Allocation,
    pub numeric: Option<BuiltinContract>,
}

/// Derive MIR declarations from the shared catalog, ignoring explicit runtime ABI rows.
macro_rules! intrinsics {
    (
        inline { $($inline:tt)* }
        runtime {
            $($runtime:ident = $export:literal
                $(($($param:ident),*))? $([$($intrinsic:tt)*])? $(-> $carrier:ident)?;)*
        }
    ) => {
        intrinsics!(@declare $($inline)* $($($($intrinsic)*)?)*);
    };
    (@declare $($variant:ident = $name:literal ($($operand:ident),*) -> ($($result:ident),*) , $effect:ident, $allocation:ident $(=> $contract:ident)?;)*) => {
        /// Built-in runtime and host services, each named after the API it implements.
        #[pliron_attr(name = "perry.intrinsic_kind", format, verifier = "succ")]
        #[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
        pub enum Intrinsic {
            $($variant,)*
        }

        impl Intrinsic {
            pub fn name(self) -> &'static str {
                match self {
                    $(Intrinsic::$variant => $name,)*
                }
            }

            /// The intrinsic named `name`.
            pub fn named(name: &str) -> Option<Self> {
                match name {
                    $($name => Some(Intrinsic::$variant),)*
                    _ => None,
                }
            }

            /// (operands, results).
            fn types(self) -> (&'static [Operand], &'static [Ty]) {
                match self {
                    $(Intrinsic::$variant => (&[$(operand!($operand)),*], &[$(Ty::$result),*]),)*
                }
            }

            pub(crate) fn policy(self) -> IntrinsicPolicy {
                match self {
                    $(Intrinsic::$variant => IntrinsicPolicy {
                        effect: ServiceEffect::$effect,
                        allocation: crate::effects::Allocation::$allocation,
                        numeric: None $(.or(Some(BuiltinContract::$contract)))?,
                    },)*
                }
            }

        }
    };
}

crate::intrinsic_catalog!(intrinsics);

/// The WIT interface of the system clock that `Date.now()` reads.
pub const SYSTEM_CLOCK: &str = "wasi:clocks/system-clock@0.3.0";
/// The WIT interface of the monotonic clock that `performance.now()` and timers read.
pub const MONOTONIC_CLOCK: &str = "wasi:clocks/monotonic-clock@0.3.0";

impl Intrinsic {
    /// The one WIT interface the service imports, and how a program names the service.
    pub fn import(self) -> Option<(&'static str, &'static str)> {
        Some(match self {
            Self::EnvGet | Self::EnvKeys => ("wasi:cli/environment@0.3.0", "process.env"),
            Self::PerformanceNow => (MONOTONIC_CLOCK, "performance.now()"),
            Self::DateNow => (SYSTEM_CLOCK, "Date.now()"),
            Self::MathRandom => ("wasi:random/insecure@0.3.0", "Math.random()"),
            Self::RandomUuid => ("wasi:random/random@0.3.0", "crypto.randomUUID()"),
            Self::BytesFillRandom => ("wasi:random/random@0.3.0", "crypto.getRandomValues()"),
            _ => return None,
        })
    }

    pub fn takes_json(self, operand: usize) -> bool {
        matches!(self.types().0.get(operand), Some(Operand::Value(Ty::Json)))
    }

    /// The number of operands.
    pub fn arity(self) -> usize {
        self.types().0.len()
    }

    /// The type of value operand `operand`; `None` for an aggregate or reference one.
    pub fn operand_type(self, ctx: &Context, operand: usize) -> Option<TypeHandle> {
        match self.types().0.get(operand)? {
            Operand::Value(ty) => Some(ty.canonical(ctx)),
            Operand::Aggregate | Operand::Reference | Operand::TypedArray => None,
        }
    }

    pub fn accepts_operand(self, ctx: &Context, operand: usize, ty: TypeHandle) -> bool {
        self.types()
            .0
            .get(operand)
            .is_some_and(|kind| kind.accepts_type(ctx, ty))
    }

    pub fn result_kinds(self) -> &'static [Ty] {
        self.types().1
    }

    pub fn result_types(self, ctx: &Context) -> impl Iterator<Item = TypeHandle> + '_ {
        self.result_kinds().iter().map(|ty| ty.get(ctx))
    }

    /// Whether the service may throw (as an ECMAScript exception).
    pub fn throws(self) -> bool {
        self.policy().effect == ServiceEffect::Throws
    }

    /// `Math.floor`, `ceil`, `trunc`, `round`, `abs`, `min` and `max`: an integer (or lossless
    /// numeric) operand type carries over to the result.
    pub(crate) fn preserves_integers(self) -> bool {
        matches!(
            self.policy().numeric,
            Some(
                BuiltinContract::Round
                    | BuiltinContract::Abs
                    | BuiltinContract::Min
                    | BuiltinContract::Max
            )
        )
    }

    /// Bitwise operators and `Math.imul`: operands convert with `ToInt32` or `ToUint32`, so
    /// the result is a 32-bit integer whatever the operand types.
    pub(crate) fn int32_operands(self) -> bool {
        self.policy().numeric == Some(BuiltinContract::Signed32) || self == Self::ShiftRightUnsigned
    }
}

/// Builtin numeric and value-range contract for `ProgramFacts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BuiltinContract {
    /// `Math.floor`, `Math.ceil`, `Math.trunc`, `Math.round`: identity on exact integers.
    Round,
    /// `Math.abs`: preserves integer domain and non-negative bounds when negation cannot overflow.
    Abs,
    /// `Math.min`: preserves common integer domain and elementwise minimum bounds.
    Min,
    /// `Math.max`: preserves common integer domain and elementwise maximum bounds.
    Max,
    /// Unsigned 32-bit result, such as a byte/buffer length, offset or unsigned shift.
    UnsignedCount,
    /// Signed 32-bit result of bitwise operations or `Math.imul`.
    Signed32,
    /// Unsigned byte read (`0..=255`).
    ByteValue,
    /// Produces or consumes an IEEE-754 `f64` number (`Math.sqrt`, `parseInt`, `parseFloat`, `Number(s)`).
    NumberOnly,
    /// Boolean numeric predicate (`Number.isInteger`, `Number.isSafeInteger`, `Number.isFinite`, `Number.isNaN`).
    Predicate,
}

/// The service `op` calls, if it is a `perry.intrinsic`.
pub(crate) fn intrinsic_of(ctx: &Context, op: Ptr<Operation>) -> Option<Intrinsic> {
    Operation::get_op::<IntrinsicOp>(op, ctx).map(|op| op.intrinsic(ctx))
}

/// Whether the operation contract permits throwing, including the selected intrinsic.
pub fn may_throw(ctx: &Context, op: Ptr<Operation>) -> bool {
    if let Some(op) = Operation::get_op::<IntrinsicOp>(op, ctx) {
        let intrinsic = op.intrinsic(ctx);
        return intrinsic.throws() || op.dispatched(ctx) && intrinsic.import().is_some();
    }
    crate::semantics::exception(ctx, op).is_some()
}

#[derive(Debug, thiserror::Error)]
pub(super) enum IntrinsicErr {
    #[error("missing intrinsic attribute")]
    Missing,
    #[error("intrinsic {0} has the wrong operand or result types")]
    Signature(String),
    #[error("perry.json_stringify produces a string, or string | undefined for an optional value")]
    Stringify,
    #[error("perry.promise_combinator takes an array of promises of one type")]
    Combinator,
    #[error("{0} has an invalid promise result type")]
    PromiseResult(&'static str),
    #[error(
        "perry.promise_settle takes a perry.promise and a matching fulfillment value or rejection reason"
    )]
    Settle,
    #[error("perry.settled_field reads a perry.settled value")]
    Settled,
}

op_schema! {
    /// A call of a host or runtime service. A dispatched one is compiled for the argument shapes
    /// that dynamic dispatch passes to a boxed built-in, which the program may never pass: without
    /// its [Intrinsic::import] it throws where another fails the compilation.
    pub IntrinsicOp(.._args) -> infallible;
    name = "perry.intrinsic";
    format = "attr($perry_intrinsic, $Intrinsic) ` (` operands(CharSpace(`,`)) `) : ` types(CharSpace(`,`)) opt_attr($perry_dispatched, $UnitAttr, label($dispatched))";
    attributes = (perry_intrinsic: Intrinsic, perry_dispatched: UnitAttr);
    constructors {
        pub new(intrinsic: Intrinsic, args: Vec<Value>) operands(args)
            => results(intrinsic.result_types(ctx).collect());
    }
    attribute(intrinsic: Intrinsic, get_attr_perry_intrinsic, set_attr_perry_intrinsic) =
        intrinsic => IntrinsicErr::Missing;
    prepare(_this) { let intrinsic = *intrinsic; }
    result(ctx, intrinsic: Intrinsic): Intrinsic = intrinsic;
    error = IntrinsicErr::Signature(intrinsic.name().into());
}

impl IntrinsicOp {
    pub fn dispatched(&self, ctx: &Context) -> bool {
        self.get_attr_perry_dispatched(ctx).is_some()
    }
}

impl OutputContract for Intrinsic {
    fn accepts(self, ctx: &Context, op: &Operation) -> bool {
        let (inputs, outputs) = self.types();
        if (Signature {
            inputs: inputs.iter().copied(),
            outputs: outputs.iter().copied(),
        })
        .accepts(ctx, op)
        {
            return true;
        }
        let Some(result) = crate::signatures::result_types(ctx, op).next() else {
            return false;
        };
        self.preserves_integers()
            && (result.deref(ctx).is::<IntegerType>()
                || result.deref(ctx).is::<crate::types::NumericType>())
            && (Signature {
                inputs: std::iter::repeat_n(result, inputs.len()),
                outputs: [result],
            })
            .accepts(ctx, op)
    }
}

op_schema! {
    /// `JSON.stringify(value)` of a typed value: records, arrays, strings, numbers, booleans,
    /// `Uint8Array`s, JSON values and their optionals.
    pub JsonStringifyOp(_value) -> infallible;
    name = "perry.json_stringify";
    format = "$0 ` : ` type($0)";
    constructors {
        pub new(_value: Value) => explicit({
            let ty = _value.get_type(ctx).deref(ctx);
            if ty.is::<OptionalType>() || ty.is::<JsonType>() {
                Ty::OptString.get(ctx)
            } else {
                Ty::String.get(ctx)
            }
        });
    }
    result(ctx): impl OutputContract = Accepts(|ctx: &Context, ty| {
        Ty::String.matches(ctx, ty) || Ty::OptString.matches(ctx, ty)
    });
    error = IntrinsicErr::Stringify;
}

op_schema! {
    /// Validate and construct the declared schema directly from text or an immutable JSON graph.
    pub JsonDecodeOp(source) -> infallible;
    name = "perry.json_decode";
    format = "$0 ` : ` type($0)";
    constructors { pub new(source: Value, target: TypeHandle) => explicit(target); }
    result(ctx, source: Value): impl OutputContract = Accepts(move |ctx: &Context, ty| {
        if Ty::String.matches(ctx, source.get_type(ctx)) { crate::JsonSchema::supports_cursor(ctx, ty) }
        else { crate::JsonSchema::supports_descriptor(ctx, ty) }
    });
    error = IntrinsicErr::Signature("json_decode".into());
    check_before Ty::Json.matches(ctx, source.get_type(ctx)) || Ty::String.matches(ctx, source.get_type(ctx))
        => IntrinsicErr::Signature("json_decode".into());
}

op_schema! {
    /// JSON round-trip normalization after schema compatibility has been proved.
    pub JsonCopyOp(source) -> infallible;
    name = "perry.json_copy";
    format = "$0 ` : ` type($0)";
    constructors { pub new(source: Value, target: TypeHandle) => explicit(target); }
    result(ctx, source: Value): impl OutputContract = Accepts(move |ctx: &Context, ty| crate::JsonCopyPlan::compatible(ctx, (source.get_type(ctx), ty)));
    error = IntrinsicErr::Signature("json_copy".into());
}
