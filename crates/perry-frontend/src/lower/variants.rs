//! Closed union construction and tag-based payload selection.
use super::*;
use crate::engine::solve::SiteResolution;
use perry_mir::join::NoConsensus;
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
        let variant = VariantType::of(ctx, value.get_type(ctx)).to_diag(ctx)?;
        let types = &self.shapes.types.source;
        let tags = match self.site(site)?.resolution {
            Some(SiteResolution::VariantTags(tags)) => {
                types.literal_names(ctx, types.ty_slice(tags))
            }
            _ => None,
        };
        let payloads = variant.cases().iter().filter_map(|(name, payload)| {
            tags.as_ref()
                .is_none_or(|tags| tags.contains(name.as_str()))
                .then_some(*payload)
        });
        let result = match perry_mir::common_carrier(ctx, payloads) {
            Ok(ty) => ty,
            Err(NoConsensus::Empty) => void_type(ctx),
            Err(NoConsensus::Mixed) => bail_diag!(
                codes::TYPE_MISMATCH,
                "narrow a heterogeneous variant by its tag before reading val"
            ),
        };
        drop(variant);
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
