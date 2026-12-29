//! Alias-preserving widening of closed aggregates with identical storage layouts.
use crate::join::Monotone;
use crate::operation_schema::op_schema;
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

impl crate::movement::Layouts for Context {
    fn promise(&self, h: TypeHandle) -> TypeHandle {
        crate::PromiseType::get(self, h).into()
    }

    fn carrier(&self, h: TypeHandle) -> crate::Carrier<TypeHandle> {
        crate::Carrier::of(self, h)
    }

    fn compatible(&self, a: TypeHandle, b: TypeHandle) -> bool {
        can_widen(self, a, b)
    }

    fn member(&self, value: TypeHandle, union: TypeHandle) -> Option<usize> {
        if !union.deref(self).is::<crate::ValueUnionType>() {
            return None;
        }
        let name = crate::value_tag(self, value)?;
        let variants = crate::variant_layout(self, union).ok()?;
        let cases = variants.cases();
        let i = cases
            .binary_search_by(|(tag, _)| tag.as_str().cmp(name))
            .ok()?;
        (cases[i].1 == Some(value)).then_some(i)
    }
}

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
    Widen,
    Import,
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
        if self == Self::Widen && a.is::<crate::ValueUnionType>() && b.is::<crate::ValueUnionType>()
        {
            let (Ok(a), Ok(b)) = (
                crate::variant_layout(ctx, source),
                crate::variant_layout(ctx, target),
            ) else {
                return false;
            };
            return a.cases().iter().all(|(tag, ty)| b.case(tag) == Some(*ty));
        }
        if b.is::<ByteInputType>() {
            return a.is::<BytesType>() || (self == Self::Import && a.is::<crate::StringType>());
        }
        if self == Self::Widen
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
            return from.is_subset_of(to) && self.accepts(ctx, a.value(), b.value(), seen);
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
            if self == Self::Widen && a.kind() != b.kind() {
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
            if a.labels() != b.labels() {
                return false;
            }
            let mut payloads = |from: Option<TypeHandle>, to: Option<TypeHandle>| match (from, to) {
                (None, None) => true,
                (Some(from), Some(to)) => self.accepts(ctx, from, to, seen),
                _ => false,
            };
            return match self {
                Self::Widen => a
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
    /// Seal or reopen the private record owned by a callable allocation.
    pub EnvironmentViewOp(value) -> infallible;
    name = "perry.environment_view";
    format = "$0 ` : ` type($0)";
    constructors { pub new(value: Value, target: TypeHandle) => explicit(target); }
    result(ctx, value: Value): impl OutputContract = Accepts(move |ctx: &Context, target:TypeHandle| {
        let source = value.get_type(ctx);
        let source = source.deref(ctx);
        let target = target.deref(ctx);
        (source.is::<RecordType>() && target.is::<crate::EnvironmentType>()) ||
            (source.is::<crate::EnvironmentType>() && target.is::<RecordType>())
    });
    error = IncompatibleLayout;
}

op_schema! {
    pub AggregateViewOp(value) -> infallible;
    name = "perry.aggregate_view";
    format = "$0 ` : ` type($0)";
    constructors { pub new(value: Value, target: TypeHandle) => explicit(target); }
    result(ctx, value: Value): impl OutputContract = Accepts(move |ctx: &Context, target| {
        can_widen(ctx, value.get_type(ctx), target)
    });
    error = IncompatibleLayout;
}

#[derive(Debug, thiserror::Error)]
#[error("aggregate widening requires compatible layouts")]
struct IncompatibleLayout;
