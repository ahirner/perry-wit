//! Explicit, checked JSON schema conversion into ordinary native aggregates.
use super::*;
use perry_hir::ir::ObjectPart;
use perry_mir::JsonSchema;

/// Accepted deviation: JSON revivers and indentation are diagnosed at compile time.
pub(super) const JSON_CALLBACKS: &str = "JSON revivers and indentation are not supported (accepted profile): parse into a typed shape and transform it in code";

impl<'s> FunctionBuilder<'s, '_> {
    /// `JSON.stringify(value)`.
    pub(super) fn stringify(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let value = self.stringify_operand(ctx, expr)?;
        Ok(self.emit_value(JsonStringifyOp::new(ctx, value), ctx))
    }

    pub(super) fn stringify_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let mut value = self.expression(ctx, expr)?;
        if let Some(src) = self.integer64_source(ctx, value) {
            value = src;
        } else if let Expr::LocalGet(id) = expr
            && let Some(int_ty) = self.locals.get(*id).and_then(|local| local.writes.integer)
            && int_ty.deref(ctx).width() == 64
        {
            let int_handle: TypeHandle = int_ty.into();
            value = self.emit_value(NumericCastOp::new(ctx, value, int_handle), ctx);
        }
        Ok(value)
    }

    pub(super) fn stringify_replaced(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        replacer: &'s Expr,
    ) -> Result<Value> {
        if matches!(replacer, Expr::Null | Expr::Undefined) {
            return self.stringify(ctx, expr);
        }
        let value = self.expression(ctx, expr)?;
        let callback = self.optional_callback(ctx, replacer)?;
        let keys = if callback.is_some() {
            self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])
        } else {
            let expected = matches!(replacer, Expr::Array(items, _) if items.is_empty())
                .then(|| ArrayType::get(ctx, StringType::get(ctx).into()).into());
            self.expression_with(ctx, replacer, expected)?
        };
        let traversal = self.intrinsic(ctx, Intrinsic::JsonReplacerBegin, vec![value, keys]);
        let body = self.new_block(ctx, "json_replacer");
        let done = self.new_block(ctx, "json_written");
        self.jump(ctx, body);
        self.switch_to(body);
        let value = self.intrinsic(ctx, Intrinsic::JsonReplacerValue, vec![traversal]);
        let replacement = if let Some(callback) = callback {
            let key = self.intrinsic(ctx, Intrinsic::JsonReplacerKey, vec![traversal]);
            let json = JsonType::get(ctx).into();
            let json =
                perry_mir::OptionalType::get_with(ctx, json, perry_mir::Absence::Both).into();
            let value = self.invoke_callback(
                ctx,
                callback,
                &[key, value],
                Some(crate::lower::inline::InlineResult::Declared(json)),
            )?;
            match value {
                Some(value) => value,
                None => self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]),
            }
        } else {
            value
        };
        let more = self.intrinsic(
            ctx,
            Intrinsic::JsonReplacerNext,
            vec![traversal, replacement],
        );
        self.branch(ctx, more, body, done);
        self.switch_to(done);
        Ok(self.intrinsic(ctx, Intrinsic::JsonReplacerFinish, vec![traversal]))
    }

    pub(super) fn decode_json(
        &mut self,
        ctx: &mut Context,
        input: Value,
        target: TypeHandle,
    ) -> Result<Value> {
        ensure_unsupported!(
            JsonSchema::supports_descriptor(ctx, target),
            "unsupported JSON schema"
        );
        Ok(self.emit_value(perry_mir::JsonDecodeOp::new(ctx, input, target), ctx))
    }

    /// Unsupported cursor targets retain the JSON value for later coercion.
    pub(super) fn parse_json_text(
        &mut self,
        ctx: &mut Context,
        text: Value,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        match expected
            .filter(|ty| !ty.deref(ctx).is::<JsonType>() && JsonSchema::supports_cursor(ctx, *ty))
        {
            Some(target) => self.decode_json(ctx, text, target),
            None => Ok(self.intrinsic(ctx, Intrinsic::JsonParse, vec![text])),
        }
    }

    pub(super) fn object_spread(
        &mut self,
        ctx: &mut Context,
        parts: &'s [ObjectPart],
        expected: Option<TypeHandle>,
        solved: Option<crate::engine::types::Ty>,
    ) -> Result<Value> {
        use crate::engine::types::{Ty, TyKind};
        let record = |ty| {
            perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))
                .filter(|r| r.deref(ctx).kind() == RecordKind::Object)
        };
        if let Some(ty) = expected
            && self.shapes.collection(ctx, ty).is_some()
        {
            bail_diag!(
                codes::TYPE_MISMATCH,
                "a plain object cannot initialize a Map or Set"
            );
        }
        if let Some(fields) = hir_compat::literal_properties(parts) {
            return self.record_literal(ctx, &fields, expected, RecordKind::Object);
        }
        let target = if solved == Some(Ty::DYNAMIC) {
            None
        } else {
            match expected.and_then(record) {
                Some(record) => Some(record),
                None => solved
                    .filter(|&ty| {
                        matches!(self.shapes.types.source.kind(ty), TyKind::Object { .. })
                    })
                    .filter(|&ty| !self.shapes.types.source.is_open(ty))
                    .map(|ty| self.shapes.resolved_binding(ty))
                    .transpose()?
                    .and_then(|b| record(b.carrier)),
            }
        };
        let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        let json = object.get_type(ctx);
        for part in parts {
            match part {
                ObjectPart::Computed { key, value } => {
                    let key = self.dynamic_operand(ctx, key)?;
                    let key = self.intrinsic(ctx, Intrinsic::JsonPropertyKey, vec![key]);
                    let value = self.dynamic_operand(ctx, value)?;
                    self.define_member(ctx, object, key, value, None, true);
                }
                ObjectPart::Define(name, expr) => {
                    let key = self.string(ctx, name);
                    let hint = target
                        .and_then(|r| r.deref(ctx).field(name))
                        .map_or(json, |(_, ty)| ty);
                    let value = self.expression_with(ctx, expr, Some(hint))?;
                    self.intrinsic_void(ctx, Intrinsic::JsonSet, vec![object, key, value]);
                }
                ObjectPart::Spread(expr) => {
                    let input = self.expression_with(ctx, expr, Some(json))?;
                    self.copy_properties(ctx, object, input, &[])?;
                }
            }
        }
        match target {
            Some(target) => self.decode_json(ctx, object, target.into()),
            None => Ok(object),
        }
    }

    pub(super) fn copy_properties(
        &mut self,
        ctx: &mut Context,
        object: Value,
        source: Value,
        excluded: &[String],
    ) -> Result<()> {
        use crate::lower::control_flow::{Holes, Input};
        if excluded.is_empty() && self.shapes.specialization.instances.dispatcher.is_none() {
            self.intrinsic_void(ctx, Intrinsic::JsonAssign, vec![object, source]);
            return Ok(());
        }
        let keys = self.intrinsic(ctx, Intrinsic::JsonEnumerableKeys, vec![source]);
        self.iterate(
            ctx,
            Input::Array(keys, Holes::Dense),
            |b, ctx, key, _, next, _| {
                let key = key.into_value(b, ctx)?;
                for name in excluded {
                    let name = b.string(ctx, name);
                    let equal = b.intrinsic(ctx, Intrinsic::JsonStrictEqual, vec![name, key]);
                    let copy = b.new_block(ctx, "copy_property");
                    b.branch(ctx, equal, next, copy);
                    b.switch_to(copy);
                }
                let value = b.dynamic_property(ctx, source, key, None)?;
                b.define_member(ctx, object, key, value, None, true);
                Ok(())
            },
        )
    }

    pub(super) fn json_operand(&mut self, ctx: &mut Context, value: Value) -> Option<Value> {
        let ty = value.get_type(ctx);
        let json = present_type(ctx, ty).deref(ctx).is::<JsonType>();
        json.then(|| self.box_json(ctx, value))
    }

    pub(super) fn dynamic_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        match expr {
            Expr::Null => Ok(self.intrinsic(ctx, Intrinsic::JsonNull, vec![])),
            Expr::Undefined => Ok(self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
            _ => {
                let value = self.expression(ctx, expr)?;
                Ok(self.box_json(ctx, value))
            }
        }
    }

    pub(super) fn box_json(&mut self, ctx: &mut Context, value: Value) -> Value {
        if value.get_type(ctx).deref(ctx).is::<JsonType>() {
            value
        } else {
            self.emit_value(perry_mir::JsonBoxOp::new(ctx, value), ctx)
        }
    }
}
