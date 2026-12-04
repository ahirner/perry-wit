use super::*;

pub(super) fn is_value_union(ctx: &Context, ty: TypeHandle) -> bool {
    present_type(ctx, ty)
        .deref(ctx)
        .is::<perry_mir::ValueUnionType>()
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn value_union_member(
        &mut self,
        ctx: &mut Context,
        value: Value,
        field: &str,
    ) -> Result<Value> {
        let cases = perry_mir::variant_cases(ctx, value.get_type(ctx)).to_diag(ctx)?;
        let mut result = None;
        for (_, payload) in &cases {
            let field_type = payload.and_then(|ty| {
                let ty = ty.deref(ctx);
                if let Some(record) = ty.downcast_ref::<RecordType>() {
                    record.field(field).map(|(_, ty)| ty)
                } else if (ty.is::<StringType>() || ty.is::<BytesType>()) && field == "length" {
                    Some(FP64Type::get(ctx).into())
                } else {
                    None
                }
            });
            if let Some(ty) = field_type {
                ensure_unsupported!(
                    result.is_none_or(|other| other == ty),
                    "union property needs one value type"
                );
                result = Some(ty);
            }
        }
        let result = result.ok_or_else(|| {
            Diagnostic::new(
                codes::TYPE_MISMATCH,
                "property does not exist on any union member",
            )
        })?;
        let result = crate::lower::coerce::admitting(ctx, result, perry_mir::Absence::Undefined);
        let field = self.named_property(ctx, value, field)?;
        self.fit(ctx, field, result)
    }
}
