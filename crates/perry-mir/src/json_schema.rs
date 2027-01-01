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
    Cursor,
}

impl JsonSchema {
    pub fn supports_descriptor(ctx: &Context, root: TypeHandle) -> bool {
        Self::supports_input(ctx, root, Usage::Graph)
    }

    pub fn unboxes(ctx: &Context, root: TypeHandle) -> bool {
        match Self::of(ctx, root) {
            Some(Self::Array(_) | Self::Record(_) | Self::Dictionary { .. } | Self::Variant(_)) => {
                false
            }
            Some(Self::Optional(value)) => Self::unboxes(ctx, value),
            Some(Self::ValueUnion(union)) => (union.deref(ctx).cases().iter())
                .all(|(_, payload)| payload.is_none_or(|ty| Self::unboxes(ctx, ty))),
            _ => Self::supports_descriptor(ctx, root),
        }
    }

    pub fn supports_boxing(ctx: &Context, root: TypeHandle) -> bool {
        Self::supports_input(ctx, root, Usage::Box)
    }

    pub fn scalar_descriptor(ctx: &Context, ty: TypeHandle) -> Option<(u32, u32)> {
        use perry_abi::layout::descriptor as d;
        let kind = match Self::of(ctx, ty) {
            Some(Self::Boolean) => d::BOOLEAN,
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
            if usage == Usage::Graph
                && crate::typed::<RecordType>(ctx, ty).is_some_and(|r| {
                    matches!(
                        r.deref(ctx).kind(),
                        RecordKind::Iterable(_) | RecordKind::Callable
                    )
                })
            {
                return true;
            }
            if let Some(choice) = ty.deref(ctx).downcast_ref::<crate::JsonChoiceType>() {
                let mut heads = std::collections::HashSet::new();
                return usage == Usage::Graph
                    || usage == Usage::Cursor
                        && choice
                            .members
                            .iter()
                            .all(|&m| crate::member_head(ctx, m).is_some_and(|h| heads.insert(h)));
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
                Some(Self::Integer(domain)) => usage == Usage::Box || domain.bits() == 64,
                Some(Self::Dictionary { .. }) => usage != Usage::Cursor,
                Some(Self::Record(record)) => {
                    let record = record.deref(ctx);
                    record.fields().is_ok_and(|fields| {
                        usage != Usage::Cursor
                            || match record.kind() {
                                RecordKind::Object | RecordKind::Tuple => true,
                                RecordKind::Sequence(bounds) => bounds.streaming(fields.len()),
                                _ => false,
                            }
                    })
                }
                Some(Self::ValueUnion(_) | Self::Variant(_)) => true,
                None if usage == Usage::Cursor => false,
                None => Self::scalar_descriptor(ctx, ty).is_some(),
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
        } else if definition.is::<FP64Type>() {
            Self::Number
        } else if Ty::Bool.matches(ctx, ty) {
            Self::Boolean
        } else if let Some(domain) = crate::integer_domain(ctx, ty) {
            Self::Integer(domain)
        } else if definition.is::<StringType>() || definition.is::<crate::JsonLiteralType>() {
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
