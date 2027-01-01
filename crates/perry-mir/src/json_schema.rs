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
    /// A declared 64-bit integer reads a number token but becomes a live BigInt.
    pub fn input_head(ctx: &Context, member: TypeHandle) -> Option<u32> {
        if crate::integer_domain(ctx, member).is_some() {
            Some(perry_abi::layout::descriptor::NUMBER_HEAD)
        } else {
            crate::member_head(ctx, member)
        }
    }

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
        let cursor = usage == Usage::Cursor;
        crate::nested_types(ctx, [root]).all(|ty| {
            let t = ty.deref(ctx);
            if let Some(record) = t.downcast_ref::<RecordType>() {
                return match (usage, record.kind()) {
                    (Usage::Graph, RecordKind::Iterable(_) | RecordKind::Callable) => true,
                    (Usage::Cursor, RecordKind::Sequence(bounds)) => record
                        .fields()
                        .is_ok_and(|fields| bounds.streaming(fields.len())),
                    (
                        Usage::Cursor,
                        RecordKind::DictionaryEntry
                        | RecordKind::Iterable(_)
                        | RecordKind::Callable,
                    ) => false,
                    _ => record.fields().is_ok(),
                };
            }
            if let Some(choice) = t.downcast_ref::<crate::JsonChoiceType>() {
                let mut heads = std::collections::HashSet::new();
                return usage == Usage::Graph
                    || cursor
                        && choice
                            .members
                            .iter()
                            .all(|&m| Self::input_head(ctx, m).is_some_and(|h| heads.insert(h)));
            }
            match Self::of(ctx, ty) {
                Some(Self::Empty | Self::Dictionary { .. }) => !cursor,
                Some(Self::Integer(domain)) => usage == Usage::Box || domain.bits() == 64,
                Some(_) => true,
                None => !cursor && Self::scalar_descriptor(ctx, ty).is_some(),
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

    pub fn has_wide_integers(ctx: &Context, root: TypeHandle) -> bool {
        crate::nested_types(ctx, [root])
            .any(|ty| crate::integer_domain(ctx, ty).is_some_and(|i| i.bits() == 64))
    }

    /// Prefer the original JSON numbers. Break ties between conversions by field path.
    pub fn integer_paths(ctx: &Context, root: TypeHandle) -> Vec<(Vec<String>, usize)> {
        let mut paths = Vec::new();
        if !Self::has_wide_integers(ctx, root) {
            return paths;
        }
        let mut pending = vec![(root, Vec::new())];
        let mut seen = pliron::utils::table::HMap::new();
        while let Some((ty, mut path)) = pending.pop() {
            if crate::integer_domain(ctx, ty).is_some_and(|i| i.bits() == 64) {
                paths.push((path, 0));
            } else if let Some(&first) = seen.get(&ty) {
                // Keep the edge even when a shared or recursive type needs no second expansion.
                if Self::has_wide_integers(ctx, ty) {
                    paths.push((path, first));
                }
            } else {
                seen.insert(ty, seen.len() + 1);
                let t = ty.deref(ctx);
                if let Some(record) = t.downcast_ref::<RecordType>() {
                    let mut fields: Vec<_> = record.fields().into_iter().flatten().collect();
                    fields.sort_unstable_by_key(|(name, _)| name);
                    for (field, child) in fields.into_iter().rev() {
                        path.push(field.clone());
                        pending.push((*child, path.clone()));
                        path.pop();
                    }
                } else if let Some(children) = crate::types::type_children(&*t) {
                    pending.extend(children.map(|child| (child, path.clone())));
                }
            }
        }
        paths.sort_unstable();
        paths
    }

    /// Whether every reachable type can be built directly from the JSON lexer.
    pub fn supports_cursor(ctx: &Context, root: TypeHandle) -> bool {
        Self::supports_input(ctx, root, Usage::Cursor)
    }
}
