//! Closed union construction and tag-based payload selection.
//!
//! Source guards (`typeof x === "number"`, `x.tag === "a"`, tracked by
//! [`crate::narrowing::Guards`]) select the payload type a read lowers to; the payload
//! read checks the tag at runtime.
use super::*;
use crate::narrowing::{Discriminant, path};
use perry_mir::{VariantNewOp, VariantPayloadOp, VariantTagOp, VariantType};

impl<'s> FunctionBuilder<'s, '_> {
    /// After `local = expr`, lowered to `assigned`, the local holds the alternative of the
    /// assigned value's own type or the case of a variant literal, as TypeScript narrows on
    /// assignment.
    pub(super) fn assignment_narrowing(
        &mut self,
        ctx: &Context,
        id: LocalId,
        (expr, assigned): (&'s Expr, Value),
        carrier: TypeHandle,
    ) {
        let type_of = crate::lower::value_unions::is_value_union(ctx, present_type(ctx, carrier))
            .then(|| perry_mir::value_tag(ctx, assigned.get_type(ctx)))
            .flatten();
        let expressions = self.shapes.specialization.instances.expressions();
        let fields = || expressions.literal(expr);
        self.variant_guards.assigned(id, expr, fields, type_of);
    }

    pub(super) fn narrow_value(
        &mut self,
        ctx: &mut Context,
        path: impl FnOnce() -> Option<crate::narrowing::Path<'s>>,
        value: Value,
    ) -> Result<Value> {
        let carrier = value.get_type(ctx);
        let ty = present_type(ctx, carrier);
        let union = crate::lower::value_unions::is_value_union(ctx, ty);
        let states = absence(ctx, carrier);
        if !union && states.is_none() {
            return Ok(value);
        }
        let Some(path) = path() else {
            return Ok(value);
        };
        let excluded = self.variant_guards.excluded(&path);
        let remaining = states
            .and_then(|state| excluded.map_or(Some(state), |excluded| state.without(excluded)));
        if !union {
            return if remaining.is_none() {
                self.defined(ctx, value)
            } else {
                Ok(value)
            };
        }
        let cases = perry_mir::variant_cases(ctx, ty).to_diag(ctx)?;
        let mut possible = cases.iter().filter(|(tag, _)| {
            self.variant_guards
                .tags(&path, Discriminant::TypeOf)
                .all(|(guard, equal)| (tag == guard) == equal)
        });
        let Some((tag, Some(result))) = possible.next() else {
            return Ok(value);
        };
        if possible.next().is_some() {
            return Ok(value);
        }
        let result = *result;
        let asserted = self
            .variant_guards
            .tags(&path, Discriminant::TypeOf)
            .any(|(guard, equal)| equal && guard == tag);
        // Negative typeof guards alone do not remove null or undefined, so the value keeps the
        // absences no guard excludes around the remaining case. With none left, the read is the
        // checked payload, as the test that excluded them may be on another read of the path.
        if let Some(states) = remaining
            && (!asserted || (tag == "object" && states.admits_null()))
        {
            let target = crate::lower::coerce::admitting(ctx, result, states);
            return self.fit(ctx, value, target);
        }
        let value = self.defined(ctx, value)?;
        Ok(self.emit_value(VariantPayloadOp::new(ctx, value, result), ctx))
    }

    pub(super) fn variant_member(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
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
        let path = path(object);
        let mut reachable = false;
        let mut payload = None;
        let mut absent = false;
        for (tag, ty) in variant.deref(ctx).cases() {
            if let Some(path) = &path
                && !self
                    .variant_guards
                    .tags(path, Discriminant::Property("tag"))
                    .all(|(guard, equal)| (tag == guard) == equal)
            {
                continue;
            }
            reachable = true;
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
        ensure_diag!(
            reachable,
            codes::TYPE_MISMATCH,
            "variant payload access has no reachable case"
        );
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
