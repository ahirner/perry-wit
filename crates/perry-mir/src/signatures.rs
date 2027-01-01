//! Canonical result types and their accepted IR types, shared by signatures and projections.
use crate::types::{ArrayType, OptionalType, PromiseType};
use pliron::{
    builtin::types::{FP64Type, IntegerType, Signedness},
    context::Context,
    r#type::TypeHandle,
};

pub(super) use pliron_control::schema::{
    Accepts, OutputContract, ResultType, Signature, TypePattern, result_types,
};

macro_rules! type_kinds {
    (
        opaque { $($(#[$doc:meta])* $native:ident $($label:literal)? => $handle:ident $params:tt $(=> $descriptor:ident)? $([$($ops:tt)*])?;)* }
        internal $internal:tt
        structural $structural:tt
        $ctx:ident, $ty:ident;
        $($(#[$meta:meta])* $kind:ident = $canonical:expr $(, accepts $accepts:expr)?;)*
    ) => {
        /// Operand and result kinds of intrinsic signatures.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Ty { $($native,)* $($(#[$meta])* $kind),* }

        impl Ty {
            pub fn canonical(self, $ctx: &Context) -> TypeHandle {
                match self {
                    $(Ty::$native => crate::types::$handle::get($ctx).into(),)*
                    $(Ty::$kind => $canonical,)*
                }
            }
        }

        impl ResultType for Ty {
            fn get(self, ctx: &Context) -> TypeHandle { self.canonical(ctx) }

            fn matches(self, $ctx: &Context, $ty: TypeHandle) -> bool {
                match self {
                    Ty::Reader if $ty == Ty::ByobReader.get($ctx) => true,
                    $($(Ty::$kind => $accepts,)?)*
                    _ => self.get($ctx) == $ty,
                }
            }
        }
    };
}

crate::types::type_catalog! {
    type_kinds, ctx, ty;
    /// A signless `i32` index proven in bounds. Verification admits any 32-bit integer signedness.
    Index = IntegerType::get(ctx, 32, Signedness::Signless).into(),
        accepts integer_width(ctx, ty) == Some(32);
    /// Unicode scalar value, or -1 for the empty result of charAt. Internal MIR only.
    Scalar = Ty::Index.get(ctx),
        accepts Ty::Index.matches(ctx, ty);
    Number = FP64Type::get(ctx).into();
    NumberOrInteger = Ty::Number.get(ctx),
        accepts ty.deref(ctx).is::<IntegerType>() || Ty::Number.matches(ctx, ty);
    Bool = Ty::Predicate.get(ctx),
        accepts integer_width(ctx, ty) == Some(1);
    /// Signless 1-bit boolean predicate.
    Predicate = IntegerType::get(ctx, 1, Signedness::Signless).into();
    /// Signless 32-bit exception status code.
    Status = Ty::Index.get(ctx);
    OptString = OptionalType::get(ctx, Ty::String.get(ctx)).into();
    NullString = OptionalType::get_with(ctx, Ty::String.get(ctx), crate::attrs::Absence::Null).into();
    OptNumber = OptionalType::get(ctx, Ty::Number.get(ctx)).into(),
        accepts optional_of(ctx, ty, Ty::Number);
    NullOptStringArray = OptionalType::get_with(ctx, Ty::OptStringArray.get(ctx), crate::attrs::Absence::Null).into();
    OptStringArray = ArrayType::get(ctx, Ty::OptString.get(ctx)).into();
    JsonArray = ArrayType::get(ctx, Ty::Json.get(ctx)).into();
    StringArray = ArrayType::get(ctx, Ty::String.get(ctx)).into();
    NumberArray = ArrayType::get(ctx, Ty::Number.get(ctx)).into();
    OptByteBuffer = OptionalType::get(ctx, Ty::ByteBuffer.get(ctx)).into();
    OptBigInt = OptionalType::get(ctx, Ty::BigInt.get(ctx)).into();
    ByteInput = crate::types::ByteInputType::get(ctx).into();
    PromiseString = PromiseType::get(ctx, Ty::String.get(ctx)).into();
    PromiseBytes = PromiseType::get(ctx, Ty::Bytes.get(ctx)).into();
    PromiseJson = PromiseType::get(ctx, Ty::Json.get(ctx)).into();
    PromiseStats = PromiseType::get(ctx, Ty::Stats.get(ctx)).into();
    PromiseStringArray = PromiseType::get(ctx, Ty::StringArray.get(ctx)).into();
    PromiseVoid = PromiseType::get(ctx, crate::void_type(ctx)).into();
    AnyPromise = Ty::PromiseVoid.get(ctx), accepts ty.deref(ctx).is::<PromiseType>();
    OptPromiseVoid = OptionalType::get_with(ctx, Ty::PromiseVoid.get(ctx), crate::attrs::Absence::Undefined).into();
    OptBytes = OptionalType::get(ctx, Ty::Bytes.get(ctx)).into(),
        accepts optional_of(ctx, ty, Ty::Bytes);
    PromiseReadResult = PromiseType::get(ctx, Ty::ReadResult.get(ctx)).into();
    NullReadable = OptionalType::get_with(ctx, Ty::Readable.get(ctx), crate::attrs::Absence::Null).into();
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
