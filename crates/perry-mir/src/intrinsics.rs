//! Host and runtime services with fixed signatures (`perry.intrinsic`).
//!
//! The builder recognizes the standard API (`console.log`, `Math.floor`, string methods,
//! `Uint8Array`, `JSON`, `Date`, and related built-ins) and emits one op per service, named by
//! [Intrinsic]. Codegen maps each intrinsic to Wasm instructions or a runtime function and
//! verifies that the WIT world imports the required host interfaces. Services that may throw
//! report their exception contract through [Intrinsic::throws] and [crate::may_throw].
use crate::signatures::{Accepts, OutputContract, ResultType, Signature, Ty, TypePattern};
use crate::types::{ArrayType, JsonType, OptionalType};
use perry_abi::layout::{ElementKind, numeric::Integer, range::Operator};
use pliron::{
    builtin::{attributes::TypeAttr, op_interfaces::OneResultInterface, types::IntegerType},
    common_traits::Verify,
    context::{Context, Ptr},
    derive::pliron_attr,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_control::op_schema;

/// Whether an operation allocates, and whether its implementation can observe caller roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Allocation {
    None,
    /// Single-step allocation where collection may occur at the compiled safe point preceding
    /// the operation.
    Atomic,
    /// Caller roots must remain published throughout the operation.
    Conservative,
}

mod catalog;
mod promises;
pub use promises::{
    AsyncResultOp, Combinator, PromiseCombinatorOp, PromisePendingOp, PromiseRejectedOp,
    PromiseResolvedOp, PromiseSettleOp, PromiseValueOp, SettleKind,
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
            Operand::TypedArray => crate::ValueKind::of(ctx, ty).is_some_and(is_typed_array),
            Operand::Reference => crate::types::is_reference(ctx, ty),
            Operand::Aggregate => {
                let deref = ty.deref(ctx);
                deref.is::<crate::types::ArrayType>()
                    || deref.is::<crate::types::RecordType>()
                    || deref.is::<crate::types::VariantType>()
            }
        }
    }
}

/// Native operations on a typed array's numeric elements.
pub struct TypedArrayOps {
    pub element: ElementKind,
    pub get: ValueIntrinsic,
    pub set: VoidIntrinsic,
    pub length: ValueIntrinsic,
    pub iter_length: ValueIntrinsic,
    pub create: ValueIntrinsic,
    pub range: ValueIntrinsic,
    fill: Intrinsic,
    set_from: Intrinsic,
    join: Intrinsic,
}

impl TypedArrayOps {
    pub fn bigint(&self) -> bool {
        self.element.bigint()
    }
    const fn new(element: ElementKind, create: ValueIntrinsic, range: ValueIntrinsic) -> Self {
        Self {
            element,
            get: if element.bigint() {
                ValueIntrinsic::TypedArrayBigIntGet
            } else {
                ValueIntrinsic::TypedArrayGet
            },
            set: if element.bigint() {
                VoidIntrinsic::TypedArrayBigIntSet
            } else {
                VoidIntrinsic::TypedArraySet
            },
            length: ValueIntrinsic::TypedArrayLength,
            iter_length: ValueIntrinsic::TypedArrayCheckedLength,
            create,
            range,
            fill: Intrinsic::TypedArrayFill,
            set_from: Intrinsic::TypedArraySetFrom,
            join: Intrinsic::TypedArrayJoin,
        }
    }

    /// The physical operation corresponding to a boxed typed-array intrinsic.
    pub fn overload(boxed: Intrinsic) -> Option<fn(&Self) -> Intrinsic> {
        use Intrinsic::*;
        Some(match boxed {
            JsonTypedArrayBytes => |_| TypedArrayBytes,
            JsonTypedArrayLength => |ops| ops.length.kind(),
            JsonTypedArrayCheckedLength => |ops| ops.iter_length.kind(),
            JsonTypedArrayRange => |ops| ops.range.kind(),
            JsonTypedArrayFill => |ops| ops.fill,
            JsonTypedArrayBigIntFill => |_| TypedArrayBigIntFill,
            JsonTypedArraySetFrom => |ops| ops.set_from,
            JsonTypedArrayJoin => |ops| ops.join,
            _ => return None,
        })
    }
}

macro_rules! typed_arrays {
    ($($kind:ident => $element:ident, $create:ident, $range:ident;)*) => {
        fn is_typed_array(kind: crate::ValueKind) -> bool {
            matches!(kind, crate::ValueKind::Bytes $(| crate::ValueKind::$kind)*)
        }

        impl TypedArrayOps {
            pub fn of(kind: crate::ValueKind) -> Option<&'static Self> {
                use Intrinsic::*;
                Some(match kind {
                    crate::ValueKind::Bytes => &Self {
                        element: ElementKind::Uint8,
                        get: ValueIntrinsic::BytesGet,
                        set: VoidIntrinsic::BytesSet,
                        length: ValueIntrinsic::BytesLength,
                        iter_length: ValueIntrinsic::BytesCheckedLength,
                        create: ValueIntrinsic::Uint8ArrayNew,
                        range: ValueIntrinsic::BytesRange,
                        fill: BytesFill,
                        set_from: BytesSetFrom,
                        join: BytesJoin,
                    },
                    $(crate::ValueKind::$kind => &const {
                        TypedArrayOps::new(ElementKind::$element, ValueIntrinsic::$create, ValueIntrinsic::$range)
                    },)*
                    _ => return None,
                })
            }
        }

        impl Intrinsic {
            pub fn returns_typed_array(self) -> bool {
                matches!(self.result_kinds(), [Ty::Bytes $(| Ty::$kind)*])
            }
        }
    };
}

typed_arrays! {
    Uint8ClampedArray => Uint8Clamped, Uint8ClampedArrayNew, Uint8ClampedArrayRange;
    Int8Array => Int8, Int8ArrayNew, Int8ArrayRange;
    Uint16Array => Uint16, Uint16ArrayNew, Uint16ArrayRange;
    Int16Array => Int16, Int16ArrayNew, Int16ArrayRange;
    Uint32Array => Uint32, Uint32ArrayNew, Uint32ArrayRange;
    Int32Array => Int32, Int32ArrayNew, Int32ArrayRange;
    Float16Array => Float16, Float16ArrayNew, Float16ArrayRange;
    Float32Array => Float32, Float32ArrayNew, Float32ArrayRange;
    Float64Array => Float64, Float64ArrayNew, Float64ArrayRange;
    BigInt64Array => BigInt64, BigInt64ArrayNew, BigInt64ArrayRange;
    BigUint64Array => BigUint64, BigUint64ArrayNew, BigUint64ArrayRange;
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
    pub allocation: crate::intrinsics::Allocation,
    pub numeric: Option<BuiltinContract>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct ValueIntrinsic(Intrinsic);

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct VoidIntrinsic(Intrinsic);

pub enum IntrinsicCall {
    Value(ValueIntrinsic),
    Void(VoidIntrinsic),
}

impl ValueIntrinsic {
    pub const fn kind(self) -> Intrinsic {
        self.0
    }

    /// This read of an error's property in a program without error views ([crate::error_views]): the
    /// read of the error's struct, which cannot throw.
    pub fn without_error_views(self) -> Self {
        match self {
            Self::ExceptionMessage => Self::ExceptionMessagePlain,
            Self::ExceptionCause => Self::ExceptionCausePlain,
            Self::ExceptionName => Self::ExceptionNamePlain,
            Self::ExceptionDisplay => Self::ExceptionDisplayPlain,
            Self::SuppressedError => Self::SuppressedErrorPlain,
            Self::SuppressedPrior => Self::SuppressedPriorPlain,
            other => other,
        }
    }
}

impl IntrinsicOp {
    pub fn value(
        ctx: &mut Context,
        service: ValueIntrinsic,
        args: Vec<Value>,
    ) -> (IntrinsicOp, Value) {
        let op = Self::new(ctx, service.kind(), args);
        let value = op.get_operation().deref(ctx).get_result(0);
        (op, value)
    }
}

impl VoidIntrinsic {
    pub const fn kind(self) -> Intrinsic {
        self.0
    }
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

        $(intrinsics!(@handle $variant $($result),*);)*

        impl Intrinsic {
            pub fn call(self) -> IntrinsicCall {
                match self {
                    $(Self::$variant => intrinsics!(@call $variant $($result),*),)*
                }
            }

            pub const DECLARATIONS: &'static str = concat!($("declare function ", $name, "(...operands: any[]): any;\n"),*);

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
            const fn types(self) -> (&'static [Operand], &'static [Ty]) {
                match self {
                    $(Intrinsic::$variant => (&[$(operand!($operand)),*], &[$(Ty::$result),*]),)*
                }
            }

            pub(crate) fn policy(self) -> IntrinsicPolicy {
                match self {
                    $(Intrinsic::$variant => IntrinsicPolicy {
                        effect: ServiceEffect::$effect,
                        allocation: crate::intrinsics::Allocation::$allocation,
                        numeric: None $(.or(Some(BuiltinContract::$contract)))?,
                    },)*
                }
            }

        }
    };
    (@handle $variant:ident) => {
        #[allow(non_upper_case_globals)]
        impl VoidIntrinsic {
            pub const $variant: Self = Self(Intrinsic::$variant);
        }
    };
    (@handle $variant:ident $result:ident) => {
        #[allow(non_upper_case_globals)]
        impl ValueIntrinsic {
            pub const $variant: Self = Self(Intrinsic::$variant);
        }
    };
    (@call $variant:ident) => { IntrinsicCall::Void(VoidIntrinsic::$variant) };
    (@call $variant:ident $result:ident) => { IntrinsicCall::Value(ValueIntrinsic::$variant) };
}

crate::intrinsic_catalog!(intrinsics);

/// The WIT interface of the system clock that `Date.now()` reads.
pub const SYSTEM_CLOCK: &str = "wasi:clocks/system-clock@0.3.0";
/// The WIT interface of the monotonic clock that `performance.now()` and timers read.
pub const MONOTONIC_CLOCK: &str = "wasi:clocks/monotonic-clock@0.3.0";

impl Intrinsic {
    /// The required WIT service and its name in a source program.
    pub fn import(self) -> Option<(&'static str, &'static str)> {
        Some(match self {
            Self::Fetch => ("wasi:http/client@0.3.0", "fetch"),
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
    pub const fn arity(self) -> usize {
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

    pub(crate) fn result_types(self, ctx: &Context) -> impl Iterator<Item = TypeHandle> + '_ {
        self.result_kinds().iter().map(|ty| ty.get(ctx))
    }

    pub(crate) fn edits_properties(self) -> bool {
        matches!(
            self,
            Self::JsonPropertyWrite
                | Self::JsonSpreadProperties
                | Self::JsonDefine
                | Self::JsonDefineProperty
                | Self::JsonDefineProperties
                | Self::JsonReflectDefineProperty
                | Self::JsonDelete
                | Self::JsonReflectDelete
        )
    }

    /// Whether the service may throw (as an ECMAScript exception).
    pub(crate) fn throws(self) -> bool {
        self.policy().effect == ServiceEffect::Throws
    }

    pub(crate) fn preserves_integers(self) -> bool {
        matches!(
            self.policy().numeric,
            Some(
                BuiltinContract::IntegerIdentity
                    | BuiltinContract::Abs
                    | BuiltinContract::Min
                    | BuiltinContract::Max
            )
        )
    }

    pub fn word_operator(self) -> Option<(Operator, Integer)> {
        Some(match self {
            Self::MathImul => (Operator::Mul, Integer::I32),
            Self::BitAnd => (Operator::And, Integer::I32),
            Self::BitOr => (Operator::Or, Integer::I32),
            Self::BitXor | Self::BitNot => (Operator::Xor, Integer::I32),
            Self::ShiftLeft => (Operator::Shl, Integer::I32),
            Self::ShiftRight => (Operator::Shr, Integer::I32),
            Self::ShiftRightUnsigned => (Operator::Shr, Integer::U32),
            _ => return None,
        })
    }
}

/// Builtin numeric and value-range contract for `ProgramFacts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BuiltinContract {
    IntegerIdentity,
    /// `Math.abs`: preserves integer domain and non-negative bounds when negation cannot overflow.
    Abs,
    /// `Math.min`: preserves common integer domain and elementwise minimum bounds.
    Min,
    /// `Math.max`: preserves common integer domain and elementwise maximum bounds.
    Max,
    ByteLength,
    /// Unsigned byte read (`0..=255`).
    ByteValue,
    /// Produces or consumes an IEEE-754 `f64` number (`Math.sqrt`, `parseInt`, `parseFloat`, `Number(s)`).
    NumberOnly,
    /// Boolean numeric predicate (`Number.isInteger`, `Number.isSafeInteger`, `Number.isFinite`, `Number.isNaN`).
    Predicate,
}

/// The service `op` calls, if it is a `perry.intrinsic`.
pub fn intrinsic_of(ctx: &Context, op: Ptr<Operation>) -> Option<Intrinsic> {
    Operation::get_op::<IntrinsicOp>(op, ctx).map(|op| op.intrinsic(ctx))
}

op_schema! {
    /// A call of a host or runtime service.
    pub IntrinsicOp(.._args) -> infallible;
    name = "perry.intrinsic";
    format = "attr($perry_intrinsic, $Intrinsic) ` (` operands(CharSpace(`,`)) `) : ` types(CharSpace(`,`))";
    constructors {
        pub new(intrinsic: Intrinsic, args: Vec<Value>) operands(args)
            => results(intrinsic.result_types(ctx).collect());
    }
    attribute(intrinsic: Intrinsic, perry_intrinsic: Intrinsic, get_attr_perry_intrinsic, set_attr_perry_intrinsic) = intrinsic;
    prepare(_this) { let intrinsic = *intrinsic; }
    result(ctx, intrinsic: Intrinsic): Intrinsic = intrinsic;
    error = format!("{} has the wrong operand or result types", intrinsic.name());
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
            && result.deref(ctx).is::<IntegerType>()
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
}

op_schema! {
    /// Validate and construct the declared schema directly from text or an immutable JSON graph.
    pub JsonDecodeOp(source) -> infallible;
    name = "perry.json_decode";
    format = "$0 ` : ` type($0) opt_attr($perry_schema, $TypeAttr, label($schema))";
    attributes = (perry_schema: TypeAttr);
    constructors { create(source: Value, storage: TypeHandle) => explicit(storage); }
    prepare(this) { let schema = this.schema(ctx); }
    result(ctx, source: Value, schema: TypeHandle): impl OutputContract = Accepts(move |ctx: &Context, storage| {
        crate::views::decodes_into(ctx, schema, storage) && crate::JsonSchema::supports_descriptor(ctx, storage) &&
        if Ty::String.matches(ctx, source.get_type(ctx)) { crate::JsonSchema::supports_cursor(ctx, schema) }
        else { crate::JsonSchema::supports_descriptor(ctx, schema) }
    });
    check Ty::Json.matches(ctx, source.get_type(ctx)) || Ty::String.matches(ctx, source.get_type(ctx))
        => "expects JSON text or a dynamic value";
}

impl JsonDecodeOp {
    pub fn new(ctx: &mut Context, source: Value, schema: TypeHandle, storage: TypeHandle) -> Self {
        let op = Self::create(ctx, source, storage);
        if schema != storage {
            op.set_attr_perry_schema(ctx, TypeAttr::new(schema));
        }
        op
    }

    pub fn schema(&self, ctx: &Context) -> TypeHandle {
        self.get_attr_perry_schema(ctx).map_or_else(
            || self.get_result(ctx).get_type(ctx),
            |attr| attr.get_type(ctx),
        )
    }
}

op_schema! {
    /// JSON round-trip normalization after schema compatibility has been proved.
    pub JsonCopyOp(source) -> infallible;
    name = "perry.json_copy";
    constructors { pub new(source: Value, target: TypeHandle) => explicit(target); }
    result(ctx, source: Value): impl OutputContract = Accepts(move |ctx: &Context, ty| crate::JsonCopyPlan::compatible(ctx, (source.get_type(ctx), ty)));
}
