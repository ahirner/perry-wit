//! Logical JSON shapes shared by decoding, serialization and copy normalization.
use crate::signatures::{ResultType, Ty};
use perry_abi::layout::numeric::Integer;
use pliron::{
    builtin::types::FP64Type,
    context::Context,
    r#type::{TypeHandle, TypedHandle},
};

use crate::{ArrayType, JsonType, OptionalType, RecordKind, RecordType, StringType, VariantType};

/// Handles keep schema classification independent of mutable IR construction.
#[derive(Clone, Copy)]
pub enum JsonSchema {
    Value,
    Empty,
    Number,
    Integer(Integer),
    Boolean,
    String,
    Optional(TypeHandle),
    Record(TypedHandle<RecordType>),
    Array(TypeHandle),
    Dictionary {
        entry: TypedHandle<RecordType>,
        value: TypeHandle,
    },
    Variant(TypedHandle<VariantType>),
    ValueUnion(TypedHandle<VariantType>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Usage {
    Box,
    Graph,
    Wire,
    Cursor,
}

impl JsonSchema {
    pub fn supports_descriptor(ctx: &Context, root: TypeHandle) -> bool {
        Self::supports_input(ctx, root, Usage::Graph)
    }

    pub(crate) fn supports_result(ctx: &Context, root: TypeHandle) -> bool {
        Self::supports_input(ctx, root, Usage::Wire)
    }

    pub fn supports_boxing(ctx: &Context, root: TypeHandle) -> bool {
        Self::supports_input(ctx, root, Usage::Box)
    }

    pub fn scalar_descriptor(ctx: &Context, ty: TypeHandle) -> Option<(u32, u32)> {
        use perry_abi::layout::descriptor as d;
        let kind = match Self::of(ctx, ty) {
            Some(Self::Boolean) => d::BOOLEAN,
            Some(Self::Number) if ty.deref(ctx).is::<crate::NumericType>() => d::JSON_NUMERIC,
            Some(Self::Number) => d::NUMBER,
            Some(Self::Empty) => d::JSON_NEVER,
            Some(Self::Integer(domain)) => {
                return Some((
                    if domain.signed() {
                        d::SIGNED_INT
                    } else {
                        d::UNSIGNED_INT
                    },
                    domain.bits(),
                ));
            }
            _ if ty.deref(ctx).is::<crate::PromiseType>() => {
                crate::BuiltinHome::PromisePrototype.descriptor()
            }
            _ => crate::types::opaque_descriptor(ctx, ty)?,
        };
        Some((kind, 0))
    }

    fn supports_input(ctx: &Context, root: TypeHandle, usage: Usage) -> bool {
        crate::nested_types(ctx, [root]).all(|ty| {
            if matches!(usage, Usage::Graph | Usage::Wire)
                && crate::typed::<RecordType>(ctx, ty)
                    .is_some_and(|r| matches!(r.deref(ctx).kind(), RecordKind::Iterable(_)))
            {
                return true;
            }
            let schema = if usage == Usage::Box {
                crate::typed::<RecordType>(ctx, ty)
                    .map(Self::Record)
                    .or_else(|| Self::of(ctx, ty))
            } else {
                Self::of(ctx, ty)
            };
            match schema {
                Some(
                    Self::Number
                    | Self::Boolean
                    | Self::String
                    | Self::Array(_)
                    | Self::Optional(_),
                ) => true,
                Some(Self::Value) => true,
                Some(Self::Empty) => usage != Usage::Cursor,
                Some(Self::Integer(domain)) => {
                    usage == Usage::Box
                        || domain.bits() == 64
                        || (usage == Usage::Graph && domain.signed() && domain.bits() == 32)
                }
                Some(Self::Dictionary { .. }) => usage != Usage::Cursor,
                Some(Self::Record(record)) => {
                    let record = record.deref(ctx);
                    record.fields().is_ok()
                        && (usage != Usage::Cursor
                            || matches!(record.kind(), RecordKind::Object | RecordKind::Tuple))
                }
                Some(Self::ValueUnion(_)) => true,
                Some(Self::Variant(variant)) => {
                    // Variant payload storage has one scalar slot, unlike record/array slots.
                    !variant.deref(ctx).cases().iter().any(|(_, payload)| {
                        payload.is_some_and(|p| {
                            crate::present_type(ctx, p)
                                .deref(ctx)
                                .is::<crate::NumericType>()
                        })
                    })
                }
                None if usage == Usage::Cursor => false,
                None => {
                    use perry_abi::layout::descriptor as d;
                    match Self::scalar_descriptor(ctx, ty) {
                        Some((d::EXCEPTION | d::JSON_DATE, _)) => usage == Usage::Box,
                        Some(_) => true,
                        None => false,
                    }
                }
            }
        })
    }

    /// Classify a MIR type into its structural JSON schema kind.
    pub fn of(ctx: &Context, ty: TypeHandle) -> Option<Self> {
        let definition = ty.deref(ctx);
        Some(if definition.is::<JsonType>() {
            Self::Value
        } else if definition.is::<crate::NeverType>() {
            Self::Empty
        } else if definition.is::<FP64Type>() || definition.is::<crate::NumericType>() {
            Self::Number
        } else if Ty::Bool.matches(ctx, ty) {
            Self::Boolean
        } else if let Some(domain) = crate::integer_domain(ctx, ty) {
            Self::Integer(domain)
        } else if definition.is::<StringType>() {
            Self::String
        } else if let Some(optional) = definition.downcast_ref::<OptionalType>() {
            Self::Optional(optional.value())
        } else if let Some(record) = RecordType::data_record(ctx, ty) {
            Self::Record(record)
        } else if let Some(array) = definition.downcast_ref::<ArrayType>() {
            let element = array.element();
            match TypedHandle::<RecordType>::from_handle(element, ctx) {
                Ok(record) if record.deref(ctx).kind() == RecordKind::DictionaryEntry => {
                    let fields = record.deref(ctx);
                    Self::Dictionary {
                        entry: record,
                        value: fields.field("_1")?.1,
                    }
                }
                _ => Self::Array(element),
            }
        } else if let Some(union) = definition.downcast_ref::<crate::ValueUnionType>() {
            Self::ValueUnion(crate::typed::<VariantType>(ctx, union.variants())?)
        } else {
            Self::Variant(crate::typed::<VariantType>(ctx, ty)?)
        })
    }

    /// Whether every reachable type can be built directly from the JSON lexer.
    pub fn supports_cursor(ctx: &Context, root: TypeHandle) -> bool {
        Self::supports_input(ctx, root, Usage::Cursor)
    }
}
