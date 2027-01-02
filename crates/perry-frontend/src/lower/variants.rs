//! Closed union construction and tag-based payload selection.
use super::*;
use crate::engine::decisions::SiteResolution;
use perry_mir::join::NoConsensus;
use perry_mir::{VariantNewOp, VariantPayloadOp, VariantTagOp, VariantType};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn variant_member(
        &mut self,
        site: &'s Expr,
        value: Value,
        field: &str,
    ) -> Result<Value> {
        if field == "tag" {
            return Ok(self
                .mir
                .emit_value(VariantTagOp::new(self.ctx, value), self.ctx));
        }
        ensure_diag!(
            field == "val",
            codes::TYPE_MISMATCH,
            "variants have tag and val only"
        );
        let variant = VariantType::of(self.ctx, value.get_type(self.ctx)).to_diag(self.ctx)?;
        let types = &self.shapes.types.source;
        let tags = match self.site(site)?.resolution {
            Some(SiteResolution::VariantTags(tags)) => {
                types.literal_names(self.ctx, types.ty_slice(tags))
            }
            _ => None,
        };
        let result = match variant.payload_type(self.ctx, tags.as_ref()) {
            Ok(ty) => ty,
            Err(NoConsensus::Empty) => void_type(self.ctx),
            Err(NoConsensus::Mixed) => {
                drop(variant);
                return self.named_property(value, field);
            }
        };
        drop(variant);
        Ok(self
            .mir
            .emit_value(VariantPayloadOp::new(self.ctx, value, result), self.ctx))
    }

    pub(super) fn variant_literal(
        &mut self,
        ty: TypeHandle,
        fields: impl Iterator<Item = (&'s str, &'s Expr)> + Clone,
    ) -> Result<Value> {
        let tag_expr = fields
            .clone()
            .find_map(|(n, e)| (n == "tag").then_some(e))
            .ok_or_else(|| Diagnostic::new(codes::TYPE_MISMATCH, "variant literal needs a tag"))?;
        let Expr::String(tag) = tag_expr else {
            bail_unsupported!("variant construction needs a literal tag");
        };
        let variant = TypedHandle::<VariantType>::from_handle(ty, self.ctx).to_diag(self.ctx)?;
        let payload = variant.deref(self.ctx).case(tag).ok_or_else(|| {
            Diagnostic::new(
                codes::TYPE_MISMATCH,
                "literal tag is not a case of this variant",
            )
        })?;
        let mut value = None;
        for (name, arg) in fields {
            if self.static_type(arg)?.is_some() {
                self.discard_function_operand(arg)?;
            } else if name == "val" {
                let payload = payload.ok_or_else(|| {
                    diag!(
                        codes::TYPE_MISMATCH,
                        "variant val must match its active case"
                    )
                })?;
                value = Some(self.coerced_operand(arg, payload)?);
            } else if name != "tag" {
                bail_diag!(codes::TYPE_MISMATCH, "variants have tag and val only");
            }
        }
        ensure_diag!(
            payload.is_some() == value.is_some(),
            codes::TYPE_MISMATCH,
            "variant val must match its active case"
        );
        Ok(self
            .mir
            .emit_value(VariantNewOp::new(self.ctx, ty, tag, value), self.ctx))
    }
}
