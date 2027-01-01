use super::*;
use indexmap::IndexMap;
use smallvec::SmallVec;

enum Key<'s> {
    Name(&'s str),
    Position(usize),
}

#[derive(Clone, Copy)]
enum Operand {
    Omitted,
    Pending,
    Written(Value),
}

struct RecordOperands {
    slots: SmallVec<[(TypeHandle, Operand); 4]>,
    order: Vec<u32>,
}

impl RecordOperands {
    fn slot(&mut self, i: usize) -> Result<&mut (TypeHandle, Operand)> {
        self.slots
            .get_mut(i)
            .ok_or_else(|| internal!("missing record slot {i}"))
    }

    fn reserve(&mut self, i: usize) -> Result<()> {
        let (_, operand) = self.slot(i)?;
        if matches!(operand, Operand::Omitted) {
            *operand = Operand::Pending;
            self.order.push(i as u32);
        }
        Ok(())
    }

    fn check_required(&self, ctx: &Context, fields: &[(String, TypeHandle)]) -> Result<()> {
        let missing: Vec<_> = fields
            .iter()
            .zip(&self.slots)
            .filter(|((_, ty), (_, slot))| {
                matches!(slot, Operand::Omitted) && !admits_undefined(ctx, *ty)
            })
            .map(|((name, _), _)| name.as_str())
            .collect();
        if !missing.is_empty() {
            bail_diag!(
                codes::MISSING_REQUIRED_FIELD,
                "missing required record fields: {}",
                missing.join(", ")
            );
        }
        Ok(())
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(in crate::lower) fn object_literal(
        &mut self,
        fields: impl Iterator<Item = (&'s str, &'s Expr)> + Clone,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let mut expected = expected.map(|ty| present_type(self.ctx, ty));
        if let Some(ty) = expected.filter(|ty| ty.deref(self.ctx).is::<perry_mir::ValueUnionType>())
        {
            expected = perry_mir::VariantType::of(self.ctx, ty)
                .to_diag(self.ctx)?
                .case("object")
                .flatten();
        }
        if let Some(ty) = expected {
            if ty.deref(self.ctx).is::<JsonType>() {
                let object = self.intrinsic(Intrinsic::JsonObject, vec![]);
                for (name, expr) in fields {
                    let value = self.expression_with(expr, expected)?;
                    self.json_put(object, name, value);
                }
                return Ok(object);
            }
            if ty.deref(self.ctx).is::<perry_mir::VariantType>() {
                return self.variant_literal(ty, fields);
            }
            if let Some((_, value, tuple)) = crate::lower::shapes::dict_entry_types(self.ctx, ty) {
                return self.dict_literal(fields, value, tuple);
            }
        }
        let record = expected
            .and_then(|ty| perry_mir::typed::<RecordType>(self.ctx, ty))
            .filter(|record| record.deref(self.ctx).kind() == RecordKind::Object);
        self.record_literal(fields.map(|(name, expr)| (Key::Name(name), expr)), record)
    }

    pub(in crate::lower) fn tuple_literal(
        &mut self,
        items: &'s [Expr],
        record: TypedHandle<RecordType>,
    ) -> Result<Value> {
        self.record_literal(
            items
                .iter()
                .enumerate()
                .map(|(i, expr)| (Key::Position(i), expr)),
            Some(record),
        )
    }

    fn record_literal(
        &mut self,
        fields: impl Iterator<Item = (Key<'s>, &'s Expr)> + Clone,
        expected: Option<TypedHandle<RecordType>>,
    ) -> Result<Value> {
        let mut writes = SmallVec::<[_; 4]>::new();
        if let Some(record) = expected {
            let definition = record.deref(self.ctx);
            let layout = definition.fields().to_diag(self.ctx)?;
            let mut operands = RecordOperands {
                slots: layout
                    .iter()
                    .map(|&(_, ty)| (ty, Operand::Omitted))
                    .collect(),
                order: Vec::with_capacity(layout.len()),
            };
            let mut fits = true;
            for (key, expr) in fields.clone() {
                let slot = match key {
                    Key::Name(name) => definition.field(name).map(|field| field.index),
                    Key::Position(i) => (i < layout.len()).then_some(i),
                };
                let erased = self.erased_operand(expr)?;
                if let Some(i) = slot {
                    operands.reserve(i)?;
                } else if !erased {
                    fits = false;
                }
                writes.push((erased, slot));
            }
            operands.check_required(self.ctx, layout)?;
            drop(definition);
            if fits {
                for ((_, expr), (_, slot)) in fields.zip(writes) {
                    if let Some(i) = slot {
                        let (ty, value) = operands.slot(i)?;
                        *value = Operand::Written(self.expression_with(expr, Some(*ty))?);
                    } else {
                        self.discard_function_operand(expr)?;
                    }
                }
                return self.allocate_record(record, operands);
            }
        }
        let mut values = IndexMap::new();
        for (i, (key, expr)) in fields.enumerate() {
            let erased = match writes.get(i) {
                Some(&(erased, _)) => erased,
                None => self.erased_operand(expr)?,
            };
            if erased {
                self.discard_function_operand(expr)?;
            } else {
                let name = match key {
                    Key::Name(name) => std::borrow::Cow::Borrowed(name),
                    Key::Position(i) => std::borrow::Cow::Owned(format!("_{i}")),
                };
                values.insert(name, self.expression_with(expr, None)?);
            }
        }
        // Without a destination the last values determine the field types.
        let fields = values
            .iter()
            .map(|(name, value)| (name.to_string(), value.get_type(self.ctx)))
            .collect();
        let record = self
            .shapes
            .mir_record(self.ctx, RecordKind::Object, fields)?;
        let mut order = vec![0; values.len()];
        let mut args = Vec::with_capacity(values.len());
        for (slot, (name, _)) in record
            .deref(self.ctx)
            .fields()
            .to_diag(self.ctx)?
            .iter()
            .enumerate()
        {
            let Some((insertion, _, value)) = values.get_full(name.as_str()) else {
                bail_internal!("missing field {name}");
            };
            *order
                .get_mut(insertion)
                .ok_or_else(|| internal!("missing insertion index"))? = slot as u32;
            args.push(*value);
        }
        Ok(self
            .mir
            .emit_value(AllocOp::ordered(self.ctx, record, args, order), self.ctx))
    }

    fn allocate_record(
        &mut self,
        record: TypedHandle<RecordType>,
        operands: RecordOperands,
    ) -> Result<Value> {
        let RecordOperands { mut slots, order } = operands;
        // Fit only the final writes, after evaluating the entire literal.
        for &index in &order {
            let Some((ty, Operand::Written(value))) = slots.get_mut(index as usize) else {
                bail_internal!("uninitialized record field");
            };
            *value = self.fit(*value, *ty).map_err(|error| {
                let definition = record.deref(self.ctx);
                match definition.fields().ok().and_then(|f| f.get(index as usize)) {
                    Some((name, _)) => error.with_note(format!("in record field '{name}'")),
                    None => error,
                }
            })?;
        }
        let mut values = Vec::with_capacity(slots.len());
        for (ty, operand) in slots {
            values.push(match operand {
                Operand::Written(value) => value,
                Operand::Omitted => self
                    .mir
                    .emit_value(OmittedOp::with_type(self.ctx, ty), self.ctx),
                Operand::Pending => bail_internal!("uninitialized record field"),
            });
        }
        Ok(self
            .mir
            .emit_value(AllocOp::ordered(self.ctx, record, values, order), self.ctx))
    }
}
