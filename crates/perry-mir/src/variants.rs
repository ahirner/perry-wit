//! Construction and checked payload access for closed tagged unions.
use crate::operation_schema::op_schema;
use crate::signatures::{Accepts, OutputContract, Signature, Ty};
use crate::{OptionalType, ValueKind, join::NoConsensus, optional::Carrier, types::VariantType};
use pliron::{
    builtin::{attributes::StringAttr, op_interfaces::OneResultInterface},
    common_traits::Verify,
    context::Context,
    op::Op,
    operation::Operation,
    result::Result,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use std::{collections::HashSet, hash::Hash};

impl VariantType {
    /// The case layout shared by tagged variants and JavaScript value unions.
    pub fn of(ctx: &Context, ty: TypeHandle) -> Result<std::cell::Ref<'_, Self>> {
        let variants = ty
            .deref(ctx)
            .downcast_ref::<crate::ValueUnionType>()
            .map_or(ty, |union| union.variants());
        std::cell::Ref::filter_map(variants.deref(ctx), |ty| ty.downcast_ref::<Self>())
            .map_err(|_| pliron::verify_error_noloc!(InvalidVariant))
    }

    pub(crate) fn payloads(&self) -> impl Iterator<Item = (&str, TypeHandle)> {
        self.cases()
            .iter()
            .filter_map(|(name, ty)| ty.map(|t| (name.as_str(), t)))
    }

    pub fn payload_type(
        &self,
        ctx: &Context,
        tags: Option<&HashSet<&str>>,
    ) -> std::result::Result<TypeHandle, NoConsensus> {
        let cases = self.cases().iter().map(|(name, ty)| (name.as_str(), *ty));
        select_carrier(ctx, tags, cases)
    }

    /// A known tag can have an empty payload.
    pub fn case(&self, tag: &str) -> Option<Option<TypeHandle>> {
        let index = self
            .cases()
            .binary_search_by(|(name, _)| name.as_str().cmp(tag))
            .ok()?;
        self.cases().get(index).map(|(_, payload)| *payload)
    }
}

pub fn variant_cases(ctx: &Context, ty: TypeHandle) -> Result<Vec<(String, Option<TypeHandle>)>> {
    Ok(VariantType::of(ctx, ty)?.cases().to_vec())
}

pub fn value_tag(ctx: &Context, ty: TypeHandle) -> Option<&'static str> {
    let kind = ValueKind::of(ctx, ty)?;
    let class = kind.class()?;
    let supported = match kind {
        ValueKind::Record => {
            ty.deref(ctx).downcast_ref::<crate::RecordType>()?.kind() == crate::RecordKind::Object
        }
        ValueKind::Bytes => true,
        _ => class.constant_truth().is_none() && crate::integer_domain(ctx, ty).is_none(),
    };
    supported.then_some(class.type_of().name())
}

#[derive(Debug, thiserror::Error)]
#[error("variant operation has an invalid tag or payload type")]
pub(crate) struct InvalidVariant;

op_schema! {
    pub VariantNewOp(..operands) -> infallible;
    name = "perry.variant_new";
    format = "attr($perry_variant_tag, $StringAttr) ` (` operands(CharSpace(`,`)) `) : ` type($0)";
    attributes = (perry_variant_tag: StringAttr);
    constructors {
        pub new(ty: TypeHandle, tag: &str, payload: Option<Value>)
            operands(payload.into_iter().collect()) => explicit(ty);
    }
    attribute(tag: String, get_attr_perry_variant_tag, set_attr_perry_variant_tag) =
        StringAttr::from(tag) => InvalidVariant;
    prepare(this) {
        <Self as OneResultInterface>::verify(this, ctx)?;
        let ty = this.get_result(ctx).get_type(ctx);
        let variant = VariantType::of(ctx, ty)?;
    }
    result(ctx, ty: TypeHandle): TypeHandle = ty;
    error = InvalidVariant;
    check variant.case(tag.as_str()).is_some_and(|payload|
        (Signature { inputs: payload, outputs: [ty] }).accepts(ctx, operands)
    ) => InvalidVariant;
}

op_schema! {
    pub VariantTagOp(value) -> infallible;
    name = "perry.variant_tag";
    format = "$0 ` : ` type($0)";
    constructors { pub new(value: Value) => infer(); }
    result(ctx): Ty = Ty::String;
    error = InvalidVariant;
    check_before VariantType::of(ctx, value.get_type(ctx)).is_ok() => InvalidVariant;
}

fn select_carrier<K: Eq + Hash>(
    ctx: &Context,
    tags: Option<&HashSet<K>>,
    cases: impl Iterator<Item = (K, Option<TypeHandle>)>,
) -> std::result::Result<TypeHandle, NoConsensus> {
    let cases = cases.map(|(tag, ty)| (tag, ty.map(|t| Carrier::of(ctx, t))));
    let result = Carrier::select(tags, cases).ok_or(NoConsensus::Mixed)?;
    let inner = result.present.ok_or(NoConsensus::Empty)?;
    Ok(result.absent.map_or(inner, |states| {
        OptionalType::get_with(ctx, inner, states).into()
    }))
}

pub fn common_carrier(
    ctx: &Context,
    values: &[Value],
) -> std::result::Result<TypeHandle, NoConsensus> {
    select_carrier(
        ctx,
        None,
        values.iter().map(|v| ((), Some(v.get_type(ctx)))),
    )
}

pub fn admits_payload(ctx: &Context, result: TypeHandle, payload: Option<TypeHandle>) -> bool {
    Carrier::of(ctx, result).admits_payload(payload.map(|ty| Carrier::of(ctx, ty)))
}

pub fn projected_cases(
    ctx: &Context,
    source: TypeHandle,
    result: TypeHandle,
) -> Result<Vec<(String, bool)>> {
    let subset = [source, result]
        .iter()
        .all(|ty| ty.deref(ctx).is::<crate::ValueUnionType>());
    let source = VariantType::of(ctx, source)?;
    if subset {
        let members = VariantType::of(ctx, result)?;
        let members = members.cases();
        if !members
            .iter()
            .all(|(tag, ty)| source.case(tag) == Some(*ty))
        {
            return pliron::verify_err_noloc!(InvalidVariant);
        }
        return Ok(members.iter().map(|(tag, _)| (tag.clone(), true)).collect());
    }
    let cases = source
        .cases()
        .iter()
        .map(|(tag, ty)| (tag.clone(), ty.map(|p| Carrier::of(ctx, p))));
    let tags = Carrier::of(ctx, result).project(cases);
    if tags.is_empty() {
        return pliron::verify_err_noloc!(InvalidVariant);
    }
    Ok(tags)
}

op_schema! {
    pub VariantPayloadOp(value) -> infallible;
    name = "perry.variant_payload";
    format = "$0 ` : ` type($0)";
    constructors { pub new(value: Value, result: TypeHandle) => explicit(result); }
    prepare(_this) { let source = value.get_type(ctx); }
    result(ctx, source: TypeHandle): impl OutputContract =
        Accepts(move |ctx: &Context, result| projected_cases(ctx, source, result).is_ok());
    error = InvalidVariant;
}
