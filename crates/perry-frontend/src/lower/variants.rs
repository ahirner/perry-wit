//! Closed union construction and tag-based payload selection.
use super::*;
use perry_mir::{VariantNewOp, VariantPayloadOp, VariantTagOp, VariantType};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn variant_member(
        &mut self,
        ctx: &mut Context,
        site: &'s Expr,
        value: Value,
        field: &str,
    ) -> Result<Value> {
        if field == "tag" {
            return Ok(self.emit_value(VariantTagOp::new(ctx, value), ctx));
        }
        ensure_diag!(
            field == "val",
            codes::TYPE_MISMATCH,
            "variants have tag and val only"
        );
        let variant =
            TypedHandle::<VariantType>::from_handle(value.get_type(ctx), ctx).to_diag(ctx)?;
        if let Some(narrowed) = self.site(site)?.narrowed {
            let result = self.shapes.resolved_binding(narrowed)?.carrier;
            return Ok(self.emit_value(VariantPayloadOp::new(ctx, value, result), ctx));
        }
        let mut payload = None;
        let mut absent = false;
        for (_, ty) in variant.deref(ctx).cases() {
            match *ty {
                Some(ty) => {
                    ensure_diag!(
                        payload.is_none_or(|other| other == ty),
                        codes::TYPE_MISMATCH,
                        "narrow a heterogeneous variant by its tag before reading val"
                    );
                    payload = Some(ty);
                }
                None => absent = true,
            }
        }
        let result = match payload {
            Some(ty) if absent => perry_mir::OptionalType::get(ctx, ty).into(),
            Some(ty) => ty,
            None => void_type(ctx),
        };
        Ok(self.emit_value(VariantPayloadOp::new(ctx, value, result), ctx))
    }

    pub(super) fn variant_literal(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        fields: &[(&str, &'s Expr)],
    ) -> Result<Value> {
        let tag_expr = fields
            .iter()
            .find_map(|&(n, e)| (n == "tag").then_some(e))
            .ok_or_else(|| Diagnostic::new(codes::TYPE_MISMATCH, "variant literal needs a tag"))?;
        let Expr::String(tag) = tag_expr else {
            bail_unsupported!("variant construction needs a literal tag");
        };
        let variant = TypedHandle::<VariantType>::from_handle(ty, ctx).to_diag(ctx)?;
        let payload = variant.deref(ctx).case(tag).ok_or_else(|| {
            Diagnostic::new(
                codes::TYPE_MISMATCH,
                "literal tag is not a case of this variant",
            )
        })?;
        let mut value = None;
        for &(name, arg) in fields {
            if self.erased_operand(arg)? {
                self.discard_function_operand(ctx, arg)?;
            } else if name == "val" {
                let payload = payload.ok_or_else(|| {
                    diag!(
                        codes::TYPE_MISMATCH,
                        "variant val must match its active case"
                    )
                })?;
                let raw = self.expression_with(ctx, arg, Some(payload))?;
                value = Some(self.fit(ctx, raw, payload)?);
            } else if name != "tag" {
                bail_diag!(codes::TYPE_MISMATCH, "variants have tag and val only");
            }
        }
        ensure_diag!(
            payload.is_some() == value.is_some(),
            codes::TYPE_MISMATCH,
            "variant val must match its active case"
        );
        Ok(self.emit_value(VariantNewOp::new(ctx, ty, tag, value), ctx))
    }
}
