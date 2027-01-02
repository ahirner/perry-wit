//! Physical domains and absence markers for MIR values.
use super::{Carrier, Holder, OptionalType, ValueKind};
use crate::{Absence, Absent, Integer, join::NoConsensus};
use pliron::{
    builtin::types::{IntegerType, Signedness},
    context::Context,
    derive::pliron_type,
    r#type::{TypeHandle, TypedHandle},
};
use std::{collections::HashSet, hash::Hash};

/// Numeric uses of signless indices are signed. Predicates have no numeric domain.
pub fn integer_domain(ctx: &Context, ty: TypeHandle) -> Option<Integer> {
    let ty = ty.deref(ctx);
    let integer = ty.downcast_ref::<IntegerType>()?;
    Integer::new(integer.width(), !integer.is_unsigned())
}

pub fn integer_type(ctx: &Context, domain: Integer) -> TypedHandle<IntegerType> {
    let sign = if domain.signed() {
        Signedness::Signed
    } else {
        Signedness::Unsigned
    };
    IntegerType::get(ctx, domain.bits(), sign)
}

/// A void result carries only `undefined`.
pub fn void_type(ctx: &Context) -> TypeHandle {
    OptionalType::get(ctx, crate::NeverType::get(ctx).into()).into()
}

/// The `T` of an optional type, if `ty` is one.
pub fn optional_value(ctx: &Context, ty: TypeHandle) -> Option<TypeHandle> {
    optional_parts(ctx, ty).map(|(value, _)| value)
}

/// The payload of an optional type, or `ty` when it has no absence states.
pub fn present_type(ctx: &Context, ty: TypeHandle) -> TypeHandle {
    carrier_of(ctx, ty).present
}

/// The absence states (`null`, `undefined` or both) of an optional type, if `ty` is one.
pub fn absence(ctx: &Context, ty: TypeHandle) -> Option<Absence> {
    carrier_of(ctx, ty).absent
}

pub fn absence_holder(ctx: &Context, ty: TypeHandle, value: Absent) -> Option<Holder> {
    let carrier = carrier_of(ctx, ty);
    let boxed = carrier.present.deref(ctx).is::<crate::JsonType>();
    carrier.holder(boxed, value)
}

/// Whether `ty` accepts an absent property or an explicit `undefined` value.
pub fn admits_undefined(ctx: &Context, ty: TypeHandle) -> bool {
    absence(ctx, ty).is_some_and(|states| states.admits(Absent::Undefined))
}

/// Whether a field write can change property presence or insertion order.
pub(crate) fn field_order_may_change(ctx: &Context, ty: TypeHandle) -> bool {
    let carrier = carrier_of(ctx, ty);
    carrier
        .absent
        .is_some_and(|states| states.admits(Absent::Undefined))
        || carrier.present.deref(ctx).is::<crate::JsonType>()
}

/// The value type and absence states of an optional type, in one lookup.
pub fn optional_parts(ctx: &Context, ty: TypeHandle) -> Option<(TypeHandle, Absence)> {
    crate::typed::<OptionalType>(ctx, ty).map(|optional| {
        let optional = optional.deref(ctx);
        (optional.value(), optional.absence())
    })
}

pub(crate) fn carrier_of(ctx: &Context, ty: TypeHandle) -> Carrier<TypeHandle> {
    let (present, absent) =
        optional_parts(ctx, ty).map_or((ty, None), |(inner, states)| (inner, Some(states)));
    Carrier { present, absent }
}

/// A known value class determines the arm even when it needs a different carrier.
pub fn union_member(
    ctx: &Context,
    union: TypeHandle,
    source: TypeHandle,
) -> Option<(&'static str, TypeHandle)> {
    let table = crate::typed::<crate::ValueUnionType>(ctx, union)?
        .deref(ctx)
        .variants();
    let tag = value_tag(ctx, source)?;
    Some((tag, crate::VariantType::of(ctx, table).ok()?.case(tag)??))
}

pub fn member_head(ctx: &Context, member: TypeHandle) -> Option<u32> {
    let class = ValueKind::of(ctx, member)?.class()?;
    perry_abi::layout::descriptor::member_head(class)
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

pub(crate) fn select_carrier<K: Eq + Hash>(
    ctx: &Context,
    tags: Option<&HashSet<K>>,
    cases: impl Iterator<Item = (K, Option<TypeHandle>)>,
) -> std::result::Result<TypeHandle, NoConsensus> {
    let cases = cases.map(|(tag, ty)| (tag, ty.map(|t| carrier_of(ctx, t))));
    let result = Carrier::select(tags, cases).ok_or(NoConsensus::Mixed)?;
    let inner = result.present.ok_or(NoConsensus::Empty)?;
    Ok(result.absent.map_or(inner, |states| {
        OptionalType::get_with(ctx, inner, states).into()
    }))
}

/// The type of one source function that captures nothing. Its only value is that function.
#[pliron_type(
    name = "perry.static_function",
    generate_get = true,
    format = "`<` $function `>`",
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct StaticFunctionType {
    function: u32,
}

impl StaticFunctionType {
    pub fn function(&self) -> u32 {
        self.function
    }

    pub fn is(ctx: &Context, ty: TypeHandle) -> bool {
        ty.deref(ctx).is::<Self>()
    }
}
