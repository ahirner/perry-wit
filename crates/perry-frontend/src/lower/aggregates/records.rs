//! Native record construction and projection.
use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    pub(in crate::lower) fn closure_value(
        &mut self,
        ctx: &mut Context,
        closure: crate::engine::ClosureValue,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let env = self.closure_environment(ctx, closure)?;
        self.function_value(ctx, closure.identity, Some(env), expected)
    }

    /// The environment record a closure captures, before any function-value wrapping.
    pub(in crate::lower) fn closure_environment(
        &mut self,
        ctx: &mut Context,
        closure: crate::engine::ClosureValue,
    ) -> Result<Value> {
        use crate::engine::EnvironmentField;
        let layout = self.shapes.environment(closure.identity)?;
        let record = layout.record;
        let plans = &self.shapes.specialization.instances;
        let mut conversions = plans.capture_conversions[closure.conversions]
            .iter()
            .copied()
            .peekable();
        let fields = &plans.environment_fields[layout.fields];
        let mut values = Vec::with_capacity(fields.len());
        for &field in fields {
            let ty = self
                .shapes
                .storage_binding(ctx, field.storage())?
                .expected_type(ctx);
            let value = match field {
                EnvironmentField::Receiver(_) => self.class_this(ctx)?,
                EnvironmentField::Unit => self.number(ctx, 0.0),
                EnvironmentField::Settler(_) => {
                    bail_internal!("promise settlement handle in a source closure")
                }
                EnvironmentField::Capture {
                    local,
                    cell: Some(_),
                    ..
                } => self.load(ctx, self.local(local)?)?,
                EnvironmentField::Capture { local, .. } => {
                    if let Some((_, conversion)) = conversions.next_if(|&(id, _)| id == local) {
                        conversion.emit(self, ctx, |b, ctx, _| b.load_local(ctx, local))?
                    } else {
                        let value = self.load_local(ctx, local)?;
                        self.narrow_value(
                            ctx,
                            || Some(crate::narrowing::Path::local(local)),
                            value,
                        )?
                    }
                }
            };
            values.push(self.fit(ctx, value, ty)?);
        }
        let order = (0..values.len() as u32).collect();
        Ok(self.emit_value(AllocOp::ordered(ctx, record, values, order), ctx))
    }

    pub(crate) fn record_literal(
        &mut self,
        ctx: &mut Context,
        fields: &[(&str, &'s Expr)],
        expected: Option<TypeHandle>,
        kind: RecordKind,
    ) -> Result<Value> {
        let expected = expected.map(|ty| present_type(ctx, ty));
        let expected = if let Some(ty) =
            expected.filter(|ty| ty.deref(ctx).is::<perry_mir::ValueUnionType>())
        {
            perry_mir::VariantType::of(ctx, ty)
                .to_diag(ctx)?
                .case("object")
                .flatten()
        } else {
            expected
        };
        if kind == RecordKind::Object {
            if fields.is_empty() && expected.is_some_and(|ty| ty.deref(ctx).is::<JsonType>()) {
                return Ok(self.intrinsic(ctx, Intrinsic::JsonObject, vec![]));
            }
            if let Some(ty) = expected
                && ty.deref(ctx).is::<perry_mir::VariantType>()
            {
                return self.variant_literal(ctx, ty, fields);
            }
            if let Some(ty) = expected
                && let Some((_, value, tuple)) =
                    crate::lower::collections::dict_entry_types(ctx, ty)
            {
                return self.dict_literal(ctx, fields, value, tuple);
            }
        }
        let expected = expected
            .and_then(|ty| perry_mir::typed::<RecordType>(ctx, ty))
            .filter(|record| record.deref(ctx).kind() == kind);
        // A function the literal's own shape erases is stored where the expected shape holds
        // the field, as one of the identities the field joins.
        let holds = |ctx: &Context, record: Option<TypedHandle<RecordType>>, name: &str| {
            record.is_some_and(|record| record.deref(ctx).field(name).is_some())
        };
        let mut retained = Vec::with_capacity(fields.len());
        for &(name, value) in fields {
            if !self.erased_operand(value)? || holds(ctx, expected, name) {
                retained.push(name);
            }
        }
        if let Some(record) = expected {
            let def = record.deref(ctx);
            let missing: Vec<_> = def
                .fields()
                .to_diag(ctx)?
                .iter()
                .filter(|(name, ty)| {
                    !admits_undefined(ctx, *ty) && !retained.contains(&name.as_str())
                })
                .map(|(name, _)| name.as_str())
                .collect();
            if !missing.is_empty() {
                bail_diag!(
                    codes::MISSING_REQUIRED_FIELD,
                    "missing required record fields: {}",
                    missing.join(", ")
                );
            }
        }
        let expected = expected.filter(|r| {
            retained
                .iter()
                .all(|name| r.deref(ctx).field(name).is_some())
        });
        let mut values = Vec::with_capacity(retained.len());
        for &(name, expr) in fields {
            if self.erased_operand(expr)? && !holds(ctx, expected, name) {
                self.discard_function_operand(ctx, expr)?;
                continue;
            }
            let hint = expected
                .and_then(|r| r.deref(ctx).field(name))
                .map(|(_, ty)| ty);
            let hint = hint.or_else(|| {
                matches!(expr, Expr::Undefined | Expr::Void(_) | Expr::Null)
                    .then(|| JsonType::get(ctx).into())
            });
            let value = self.expression_with(ctx, expr, hint)?;
            if let Some((_, previous)) = values.iter_mut().find(|(key, _)| *key == name) {
                *previous = value;
            } else {
                values.push((name, value));
            }
        }
        let record = match expected {
            Some(record) => record,
            None => self.shapes.mir_record(
                ctx,
                values
                    .iter()
                    .map(|(name, v)| (name.to_string(), v.get_type(ctx)))
                    .collect(),
            )?,
        };
        // Each field's type with the value written to it, if any.
        let mut slots: Vec<(TypeHandle, Option<Value>)> =
            (record.deref(ctx).fields().to_diag(ctx)?)
                .iter()
                .map(|&(_, ty)| (ty, None))
                .collect();
        let mut order = Vec::with_capacity(values.len());
        for (name, value) in values {
            let (i, slot) = record
                .deref(ctx)
                .field(name)
                .and_then(|(i, _)| Some((i, slots.get_mut(i)?)))
                .ok_or_else(|| internal!("missing field {name}"))?;
            slot.1 = Some(
                self.fit(ctx, value, slot.0)
                    .map_err(|err| err.with_note(format!("in record field '{name}'")))?,
            );
            order.push(i as u32);
        }
        let slots = slots
            .into_iter()
            .map(|(ty, slot)| {
                slot.unwrap_or_else(|| self.emit_value(OmittedOp::with_type(ctx, ty), ctx))
            })
            .collect();
        Ok(self.emit_value(AllocOp::ordered(ctx, record, slots, order), ctx))
    }

    pub(crate) fn object_rest(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        excluded: &[String],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let source = self.defined_operand(ctx, object)?;
        let native = perry_mir::typed::<RecordType>(ctx, source.get_type(ctx));
        let target = match (
            expected.and_then(|ty| perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))),
            native,
        ) {
            (Some(target), _) => Some(target),
            (None, Some(record)) => {
                let fields = record
                    .deref(ctx)
                    .fields()
                    .to_diag(ctx)?
                    .iter()
                    .filter(|(name, _)| !excluded.contains(name))
                    .cloned()
                    .collect();
                Some(self.shapes.mir_record(ctx, fields)?)
            }
            _ => None,
        };
        let json = JsonType::get(ctx).into();
        let source = self.fit(ctx, source, json)?;
        let result = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        self.copy_properties(ctx, result, source, excluded)?;
        match target {
            Some(target) => self.decode_json(ctx, result, target.into()),
            None => Ok(result),
        }
    }

    pub(in crate::lower) fn copy_record(
        &mut self,
        ctx: &mut Context,
        source: Value,
        record: TypedHandle<RecordType>,
        mut copy_field: impl FnMut(&mut Self, &mut Context, Value, TypeHandle) -> Result<Value>,
    ) -> Result<Value> {
        let fields = record.deref(ctx).fields().to_diag(ctx)?.to_vec();
        let mut values = Vec::with_capacity(fields.len());
        let callable = record.deref(ctx).kind() == RecordKind::Callable;
        for (name, ty) in fields {
            if callable
                && perry_mir::typed::<RecordType>(ctx, source.get_type(ctx))
                    .is_some_and(|r| r.deref(ctx).field(&name).is_none())
            {
                values.push(self.emit_value(OmittedOp::with_type(ctx, ty), ctx));
                continue;
            }
            let field = self.record_field(ctx, source, &name)?;
            let value = if admits_undefined(ctx, field.get_type(ctx)) && admits_undefined(ctx, ty) {
                let present = FieldPresentOp::new(ctx, source, name).to_diag(ctx)?;
                let present = self.emit_value(present, ctx);
                self.choose(
                    ctx,
                    ty,
                    present,
                    |b, ctx| copy_field(b, ctx, field, ty),
                    |b, ctx| Ok(b.emit_value(OmittedOp::with_type(ctx, ty), ctx)),
                )?
            } else {
                copy_field(self, ctx, field, ty)?
            };
            values.push(value);
        }
        let value = self.emit_value(AllocOp::ordered(ctx, record, values, Vec::new()), ctx);
        // An object's dynamic properties carry over; a decoded tuple's extra word is its source.
        if record.deref(ctx).kind() == RecordKind::Object {
            self.intrinsic_void(ctx, Intrinsic::JsonSpread, vec![value, source]);
        }
        Ok(value)
    }
}
