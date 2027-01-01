//! Alias-preserving widening of closed aggregates with identical storage layouts.
use crate::join::Monotone;
use crate::signatures::{Accepts, OutputContract};
use crate::types::{ArrayType, ByteInputType, BytesType, OptionalType, RecordType, VariantType};
use pliron::{
    common_traits::Verify,
    context::Context,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    utils::table::HSet,
    value::Value,
};
use pliron_control::op_schema;

/// Only matching record fields, array elements, and variant cases may widen their admitted states.
/// No field is added, removed, reordered or converted to another representation.
pub fn can_widen(ctx: &Context, source: TypeHandle, target: TypeHandle) -> bool {
    let present = crate::present_type(ctx, source);
    let aggregate = present.deref(ctx).is::<RecordType>()
        || present.deref(ctx).is::<ArrayType>()
        || present.deref(ctx).is::<crate::PromiseType>()
        || present.deref(ctx).is::<VariantType>()
        || present.deref(ctx).is::<crate::ValueUnionType>();
    aggregate && Relation::Widen.accepts(ctx, source, target, &mut HSet::new())
}
/// Whether the import ABI can consume a value through its existing MIR representation.
pub fn accepts_import_input(ctx: &Context, source: TypeHandle, target: TypeHandle) -> bool {
    Relation::Import.accepts(ctx, source, target, &mut HSet::new())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Relation {
    Decode,
    Widen,
    Import,
}

/// Covers storage changes during construction, before aliases can observe the result.
pub(crate) fn decodes_into(ctx: &Context, schema: TypeHandle, storage: TypeHandle) -> bool {
    Relation::Decode.accepts(ctx, schema, storage, &mut HSet::new())
}

impl Relation {
    fn accepts(
        self,
        ctx: &Context,
        source: TypeHandle,
        target: TypeHandle,
        seen: &mut HSet<(TypeHandle, TypeHandle)>,
    ) -> bool {
        if source == target || !seen.insert((source, target)) {
            return true;
        }
        let (a, b) = (source.deref(ctx), target.deref(ctx));
        if self == Self::Decode {
            if crate::present_type(ctx, target)
                .deref(ctx)
                .is::<crate::JsonType>()
                || a.is::<crate::NeverType>()
            {
                return true;
            }
            if a.is::<crate::JsonLiteralType>() && b.is::<crate::StringType>() {
                return true;
            }
            if let Some(choice) = a.downcast_ref::<crate::JsonChoiceType>() {
                return choice
                    .members
                    .iter()
                    .all(|&arm| self.accepts(ctx, arm, target, seen));
            }
            if let Some(union) = b.downcast_ref::<crate::ValueUnionType>()
                && !a.is::<OptionalType>()
            {
                if let Some(from) = a.downcast_ref::<crate::ValueUnionType>() {
                    return self.accepts(ctx, from.variants(), union.variants(), seen);
                }
                return crate::union_member(ctx, target, source)
                    .is_some_and(|(_, member)| self.accepts(ctx, source, member, seen));
            }
            if let Some(variant) = a.downcast_ref::<VariantType>()
                && let Some(record) = b.downcast_ref::<RecordType>()
                && let Some(slot) = record.tagged_payload(ctx)
            {
                return variant.cases().iter().all(|(_, source)| match source {
                    Some(source) => self.accepts(ctx, *source, slot, seen),
                    None => crate::admits_undefined(ctx, slot),
                });
            }
            if let Some(record) = a.downcast_ref::<RecordType>()
                && matches!(
                    record.kind(),
                    crate::RecordKind::Tuple | crate::RecordKind::Sequence(_)
                )
                && let Some(array) = b.downcast_ref::<ArrayType>()
            {
                return record.fields().is_ok_and(|fields| {
                    fields
                        .iter()
                        .all(|(_, ty)| self.accepts(ctx, *ty, array.element(), seen))
                });
            }
        }
        if self == Self::Widen && a.is::<crate::ValueUnionType>() && b.is::<crate::ValueUnionType>()
        {
            let (Ok(a), Ok(b)) = (VariantType::of(ctx, source), VariantType::of(ctx, target))
            else {
                return false;
            };
            return a.cases().iter().all(|(tag, ty)| b.case(tag) == Some(*ty));
        }
        if b.is::<ByteInputType>() {
            return a.is::<BytesType>() || (self == Self::Import && a.is::<crate::StringType>());
        }
        if self != Self::Import
            && !a.is::<OptionalType>()
            && let Some(b) = b.downcast_ref::<OptionalType>()
        {
            return self.accepts(ctx, source, b.value(), seen);
        }
        if let (Some(a), Some(b)) = (
            a.downcast_ref::<OptionalType>(),
            b.downcast_ref::<OptionalType>(),
        ) {
            let (from, to) = (a.absence(), b.absence());
            let uninhabited = self == Self::Import && a.value().deref(ctx).is::<crate::NeverType>();
            return from.is_subset_of(to)
                && (uninhabited || self.accepts(ctx, a.value(), b.value(), seen));
        }
        if let (Some(a), Some(b)) = (a.downcast_ref::<ArrayType>(), b.downcast_ref::<ArrayType>()) {
            return self.accepts(ctx, a.element(), b.element(), seen);
        }
        if let (Some(a), Some(b)) = (
            a.downcast_ref::<crate::PromiseType>(),
            b.downcast_ref::<crate::PromiseType>(),
        ) {
            return self == Self::Widen && a.value().deref(ctx).is::<crate::NeverType>()
                || self.accepts(ctx, a.value(), b.value(), seen);
        }
        if let (Some(a), Some(b)) = (
            a.downcast_ref::<RecordType>(),
            b.downcast_ref::<RecordType>(),
        ) {
            if self != Self::Import && a.kind() != b.kind() {
                return false;
            }
            let (Ok(a), Ok(b)) = (a.fields(), b.fields()) else {
                return false;
            };
            if a.len() == b.len() {
                return a
                    .iter()
                    .zip(b)
                    .all(|((a, at), (b, bt))| a == b && self.accepts(ctx, *at, *bt, seen));
            }
            if self == Self::Import && is_tagged_result_record(ctx, b) {
                return a.iter().all(|(an, at)| {
                    b.iter()
                        .find(|(bn, _)| bn == an)
                        .is_some_and(|(_, bt)| self.accepts(ctx, *at, *bt, seen))
                }) && b.iter().all(|(bn, bt)| {
                    a.iter().any(|(an, _)| an == bn) || crate::admits_undefined(ctx, *bt)
                });
            }
            return false;
        }
        if let (Some(a), Some(b)) = (
            a.downcast_ref::<VariantType>(),
            b.downcast_ref::<VariantType>(),
        ) {
            let mut payloads = |from: Option<TypeHandle>, to: Option<TypeHandle>| match (from, to) {
                (None, None) => true,
                (Some(from), Some(to)) => self.accepts(ctx, from, to, seen),
                _ => false,
            };
            return match self {
                Self::Widen | Self::Decode => a
                    .cases()
                    .iter()
                    .all(|(name, from)| b.case(name).is_some_and(|to| payloads(*from, to))),
                Self::Import => {
                    a.cases().len() == b.cases().len()
                        && a.cases()
                            .iter()
                            .zip(b.cases())
                            .all(|((n, from), (m, to))| n == m && payloads(*from, *to))
                }
            };
        }
        false
    }
}

fn is_tagged_result_record(ctx: &Context, fields: &[(String, TypeHandle)]) -> bool {
    let mut has_ok = false;
    for (name, ty) in fields {
        if name == crate::RESULT_TAG {
            let is_bool = ty
                .deref(ctx)
                .downcast_ref::<pliron::builtin::types::IntegerType>()
                .is_some_and(|int| int.width() == 1);
            if !is_bool {
                return false;
            }
            has_ok = true;
        } else if !crate::RESULT_PAYLOADS.contains(&name.as_str()) {
            return false;
        }
    }
    has_ok
}

op_schema! {
    pub AggregateViewOp(value) -> infallible;
    name = "perry.aggregate_view";
    constructors { pub new(value: Value, target: TypeHandle) => explicit(target); }
    result(ctx, value: Value): impl OutputContract = Accepts(move |ctx: &Context, target| {
        can_widen(ctx, value.get_type(ctx), target)
    });
}
