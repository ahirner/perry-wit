//! Canonical result types and their accepted IR types, shared by signatures and projections.
use crate::types::{
    AbortControllerType, AbortSignalType, ArrayType, BytesType, DateType, ExceptionType,
    HeadersType, InstantType, JsonType, OptionalType, PlainDateTimeType, PlainDateType,
    PromiseType, ReadResultType, ReadableType, ReaderType, RequestType, ResponseType, StatsType,
    StringType, WritableType, WriterType,
};
use pliron::{
    builtin::types::{FP64Type, IntegerType, Signedness},
    context::Context,
    r#type::{TypeHandle, Typed},
};

impl crate::RegisterTypes {
    pub fn new(ctx: &Context) -> Self {
        Self {
            boolean: Ty::Bool.canonical(ctx),
            integer: crate::integer_type(ctx, perry_abi::layout::numeric::Integer::I32).into(),
            number: Ty::Number.canonical(ctx),
            string: Ty::String.canonical(ctx),
            bigint: Ty::BigInt.canonical(ctx),
            dynamic: Ty::Json.canonical(ctx),
            regex: Ty::Regex.canonical(ctx),
            exception: Ty::Exception.canonical(ctx),
            never: crate::NeverType::get(ctx).into(),
        }
    }
}

pub(super) trait ResultType: Copy {
    fn get(self, ctx: &Context) -> TypeHandle;
    fn matches(self, ctx: &Context, ty: TypeHandle) -> bool;
}

impl ResultType for TypeHandle {
    fn get(self, _: &Context) -> TypeHandle {
        self
    }

    fn matches(self, _: &Context, ty: TypeHandle) -> bool {
        self == ty
    }
}

macro_rules! type_kinds {
    ($ctx:ident, $ty:ident;
        $($(#[$meta:meta])* $kind:ident = $canonical:expr $(, accepts $accepts:expr)?;)*
    ) => {
        /// Operand and result kinds of intrinsic signatures.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Ty { $($(#[$meta])* $kind),* }

        impl Ty {
            pub fn canonical(self, $ctx: &Context) -> TypeHandle {
                match self { $(Ty::$kind => $canonical),* }
            }
        }

        impl ResultType for Ty {
            fn get(self, ctx: &Context) -> TypeHandle { self.canonical(ctx) }
            /// Whether `ty` is the canonical type or an explicitly accepted alternative:
            /// indices and intrinsic booleans admit any signedness, readers include BYOB,
            /// and optional numbers and bytes (including `Promise<void>`) admit any absence.
            fn matches(self, $ctx: &Context, $ty: TypeHandle) -> bool {
                match self {
                    $(Ty::$kind => type_kinds!(@accept self, $ctx, $ty $(, $accepts)?)),*
                }
            }
        }
    };
    (@accept $kind:ident, $ctx:ident, $ty:ident, $accepts:expr) => { $accepts };
    (@accept $kind:ident, $ctx:ident, $ty:ident) => { $ty == $kind.get($ctx) };
}

type_kinds! {
    ctx, ty;
    BigInt = crate::types::BigIntType::get(ctx).into();
    /// A signless `i32` index proven in bounds. Verification admits any 32-bit integer signedness.
    Index = IntegerType::get(ctx, 32, Signedness::Signless).into(),
        accepts integer_width(ctx, ty) == Some(32);
    /// Unicode scalar value, or -1 for the empty result of charAt. Internal MIR only.
    Scalar = Ty::Index.get(ctx),
        accepts Ty::Index.matches(ctx, ty);
    Number = FP64Type::get(ctx).into();
    Numeric = Ty::Number.get(ctx),
        accepts ty.deref(ctx).is::<crate::types::NumericType>()
            || Ty::NumberOrInteger.matches(ctx, ty);
    NumberOrInteger = Ty::Number.get(ctx),
        accepts ty.deref(ctx).is::<IntegerType>() || Ty::Number.matches(ctx, ty);
    Bool = Ty::Predicate.get(ctx),
        accepts integer_width(ctx, ty) == Some(1);
    /// Signless 1-bit boolean predicate.
    Predicate = IntegerType::get(ctx, 1, Signedness::Signless).into();
    /// Signless 32-bit exception status code.
    Status = Ty::Index.get(ctx);
    String = StringType::get(ctx).into();
    OptString = OptionalType::get(ctx, Ty::String.get(ctx)).into();
    WeakCollection = crate::WeakCollectionType::get(ctx).into();
    WeakRef = crate::WeakRefType::get(ctx).into();
    NullString = OptionalType::get_with(ctx, Ty::String.get(ctx), crate::Absence::Null).into();
    OptNumber = OptionalType::get(ctx, Ty::Number.get(ctx)).into(),
        accepts optional_of(ctx, ty, Ty::Number);
    NullOptStringArray = OptionalType::get_with(ctx, Ty::OptStringArray.get(ctx), crate::Absence::Null).into();
    OptStringArray = ArrayType::get(ctx, Ty::OptString.get(ctx)).into();
    JsonArray = ArrayType::get(ctx, Ty::Json.get(ctx)).into();
    StringArray = ArrayType::get(ctx, Ty::String.get(ctx)).into();
    NumberArray = ArrayType::get(ctx, Ty::Number.get(ctx)).into();
    FloatOrTaggedArray = Ty::NumberArray.get(ctx),
        accepts Ty::NumberArray.matches(ctx, ty) || ty.deref(ctx).downcast_ref::<ArrayType>()
            .is_some_and(|array| array.element().deref(ctx).is::<crate::types::NumericType>());
    NumericArray = Ty::NumberArray.get(ctx),
        accepts ty.deref(ctx).downcast_ref::<ArrayType>()
            .is_some_and(|array| Ty::Numeric.matches(ctx, array.element()));
    Bytes = BytesType::get(ctx).into();
    Uint8ClampedArray = crate::types::Uint8ClampedArrayType::get(ctx).into();
    Int8Array = crate::types::Int8ArrayType::get(ctx).into();
    Uint16Array = crate::types::Uint16ArrayType::get(ctx).into();
    Int16Array = crate::types::Int16ArrayType::get(ctx).into();
    Uint32Array = crate::types::Uint32ArrayType::get(ctx).into();
    Int32Array = crate::types::Int32ArrayType::get(ctx).into();
    Float16Array = crate::types::Float16ArrayType::get(ctx).into();
    Float32Array = crate::types::Float32ArrayType::get(ctx).into();
    Float64Array = crate::types::Float64ArrayType::get(ctx).into();
    BigInt64Array = crate::types::BigInt64ArrayType::get(ctx).into();
    BigUint64Array = crate::types::BigUint64ArrayType::get(ctx).into();
    OptByteBuffer = OptionalType::get(ctx, Ty::ByteBuffer.get(ctx)).into();
    OptBigInt = OptionalType::get(ctx, Ty::BigInt.get(ctx)).into();
    DataView = crate::types::DataViewType::get(ctx).into();
    ByteBuffer = crate::types::ByteBufferType::get(ctx).into();
    ByobReader = crate::types::ByobReaderType::get(ctx).into();
    ByteInput = crate::types::ByteInputType::get(ctx).into();
    Url = crate::types::UrlType::get(ctx).into();
    SearchParams = crate::types::SearchParamsType::get(ctx).into();
    Json = JsonType::get(ctx).into();
    Date = DateType::get(ctx).into();
    Encoder = crate::types::EncoderType::get(ctx).into();
    Decoder = crate::types::DecoderType::get(ctx).into();
    Regex = crate::types::RegexType::get(ctx).into();
    Exception = ExceptionType::get(ctx).into();
    Stats = StatsType::get(ctx).into();
    PromiseString = PromiseType::get(ctx, Ty::String.get(ctx)).into();
    PromiseBytes = PromiseType::get(ctx, Ty::Bytes.get(ctx)).into();
    PromiseJson = PromiseType::get(ctx, Ty::Json.get(ctx)).into();
    PromiseStats = PromiseType::get(ctx, Ty::Stats.get(ctx)).into();
    PromiseStringArray = PromiseType::get(ctx, Ty::StringArray.get(ctx)).into();
    PromiseVoid = PromiseType::get(ctx, crate::void_type(ctx)).into();
    AnyPromise = Ty::PromiseVoid.get(ctx), accepts ty.deref(ctx).is::<PromiseType>();
    OptPromiseVoid = OptionalType::get_with(ctx, Ty::PromiseVoid.get(ctx), crate::Absence::Undefined).into();
    OptBytes = OptionalType::get(ctx, Ty::Bytes.get(ctx)).into(),
        accepts optional_of(ctx, ty, Ty::Bytes);
    Headers = HeadersType::get(ctx).into();
    Response = ResponseType::get(ctx).into();
    Request = RequestType::get(ctx).into();
    Writable = WritableType::get(ctx).into();
    Writer = WriterType::get(ctx).into();
    Readable = ReadableType::get(ctx).into();
    Reader = ReaderType::get(ctx).into(),
        accepts ty == Ty::Reader.get(ctx) || ty == Ty::ByobReader.get(ctx);
    ReadResult = ReadResultType::get(ctx).into();
    PromiseReadResult = PromiseType::get(ctx, Ty::ReadResult.get(ctx)).into();
    AbortController = AbortControllerType::get(ctx).into();
    AbortSignal = AbortSignalType::get(ctx).into();
    Instant = InstantType::get(ctx).into();
    PlainDate = PlainDateType::get(ctx).into();
    PlainDateTime = PlainDateTimeType::get(ctx).into();
    NullReadable = OptionalType::get_with(ctx, Ty::Readable.get(ctx), crate::Absence::Null).into();
    PromiseResponse = PromiseType::get(ctx, Ty::Response.get(ctx)).into();
}

fn integer_width(ctx: &Context, ty: TypeHandle) -> Option<u32> {
    ty.deref(ctx)
        .downcast_ref::<IntegerType>()
        .map(|integer| integer.width())
}

fn optional_of(ctx: &Context, ty: TypeHandle, value: Ty) -> bool {
    crate::types::optional_value(ctx, ty) == Some(value.get(ctx))
}

#[derive(Debug, thiserror::Error)]
#[error("record projection is missing its field name")]
pub(super) struct MissingProjectionField;

pub(super) trait TypePattern: Copy {
    fn accepts_type(self, ctx: &Context, ty: TypeHandle) -> bool;
}

impl<T: ResultType> TypePattern for T {
    fn accepts_type(self, ctx: &Context, ty: TypeHandle) -> bool {
        self.matches(ctx, ty)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum TypeMismatch {
    Count,
    Type(usize),
}

pub(super) fn type_mismatch<T: TypePattern>(
    ctx: &Context,
    expected: impl ExactSizeIterator<Item = T>,
    actual: impl ExactSizeIterator<Item = TypeHandle>,
) -> Option<TypeMismatch> {
    if expected.len() != actual.len() {
        Some(TypeMismatch::Count)
    } else {
        expected
            .zip(actual)
            .position(|(e, a)| !e.accepts_type(ctx, a))
            .map(TypeMismatch::Type)
    }
}

pub(super) fn operand_types<'a>(
    ctx: &'a Context,
    op: &'a pliron::operation::Operation,
) -> impl ExactSizeIterator<Item = TypeHandle> + 'a {
    (0..op.get_num_operands()).map(|i| op.get_operand(i).get_type(ctx))
}

pub(super) fn result_types<'a>(
    ctx: &'a Context,
    op: &'a pliron::operation::Operation,
) -> impl ExactSizeIterator<Item = TypeHandle> + 'a {
    (0..op.get_num_results()).map(|i| op.get_result(i).get_type(ctx))
}

pub(super) struct Signature<I, O> {
    pub inputs: I,
    pub outputs: O,
}
impl<I, O> OutputContract for Signature<I, O>
where
    I: IntoIterator<Item: TypePattern, IntoIter: ExactSizeIterator>,
    O: IntoIterator<Item: TypePattern, IntoIter: ExactSizeIterator>,
{
    fn accepts(self, ctx: &Context, op: &pliron::operation::Operation) -> bool {
        type_mismatch(ctx, self.inputs.into_iter(), operand_types(ctx, op)).is_none()
            && type_mismatch(ctx, self.outputs.into_iter(), result_types(ctx, op)).is_none()
    }
}

pub(super) trait OutputContract {
    fn accepts(self, ctx: &Context, op: &pliron::operation::Operation) -> bool;
}

impl<T: ResultType> OutputContract for T {
    fn accepts(self, ctx: &Context, op: &pliron::operation::Operation) -> bool {
        op.get_num_results() == 1 && self.matches(ctx, op.get_result(0).get_type(ctx))
    }
}

impl OutputContract for () {
    fn accepts(self, _: &Context, op: &pliron::operation::Operation) -> bool {
        op.get_num_results() == 0
    }
}

pub(super) struct Accepts<F>(pub F);
impl<F: FnOnce(&Context, TypeHandle) -> bool> OutputContract for Accepts<F> {
    fn accepts(self, ctx: &Context, op: &pliron::operation::Operation) -> bool {
        op.get_num_results() == 1 && self.0(ctx, op.get_result(0).get_type(ctx))
    }
}

#[derive(Clone, Copy)]
pub(super) struct OptionalPayload(pub TypeHandle);
impl ResultType for OptionalPayload {
    fn get(self, ctx: &Context) -> TypeHandle {
        OptionalType::get(ctx, self.0).into()
    }
    fn matches(self, ctx: &Context, ty: TypeHandle) -> bool {
        crate::types::optional_value(ctx, ty) == Some(self.0)
    }
}
