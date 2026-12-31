use super::*;
use perry_mir::join::{NoConsensus, consensus};

pub(super) fn is_value_union(ctx: &Context, ty: TypeHandle) -> bool {
    present_type(ctx, ty)
        .deref(ctx)
        .is::<perry_mir::ValueUnionType>()
}

pub(super) fn shared_members(
    ctx: &Context,
    left: TypeHandle,
    right: TypeHandle,
) -> Option<TypeHandle> {
    if !is_value_union(ctx, left) || !is_value_union(ctx, right) {
        return None;
    }
    let members = perry_mir::VariantType::of(ctx, right).ok()?;
    let mut shared = perry_mir::VariantType::of(ctx, left).ok()?.cases().to_vec();
    shared.retain(|(tag, ty)| members.case(tag) == Some(*ty));
    match shared[..] {
        [] => None,
        [(_, member)] => member,
        _ => {
            let variants = perry_mir::VariantType::get(ctx, shared).into();
            Some(perry_mir::ValueUnionType::get(ctx, variants).into())
        }
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn value_union_member(
        &mut self,
        ctx: &mut Context,
        value: Value,
        field: &str,
    ) -> Result<Value> {
        let variant = perry_mir::VariantType::of(ctx, value.get_type(ctx)).to_diag(ctx)?;
        let mut fields = variant.cases().iter().filter_map(|(_, payload)| {
            let ty = (*payload)?.deref(ctx);
            if let Some(record) = ty.downcast_ref::<RecordType>() {
                record.field(field).map(|(_, ty)| ty)
            } else if (ty.is::<StringType>() || ty.is::<BytesType>()) && field == "length" {
                Some(FP64Type::get(ctx).into())
            } else {
                None
            }
        });
        let result = consensus(&mut fields, None);
        drop(variant);
        let result = match result {
            Ok(ty) => ty,
            Err(NoConsensus::Empty) => bail_diag!(
                codes::TYPE_MISMATCH,
                "property does not exist on any union member"
            ),
            Err(NoConsensus::Mixed) => return self.named_property(ctx, value, field),
        };
        let result = crate::lower::carriers::admitting(ctx, result, perry_mir::Absence::Undefined);
        let field = self.named_property(ctx, value, field)?;
        self.fit(ctx, field, result)
    }
}
