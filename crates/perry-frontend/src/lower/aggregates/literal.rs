use super::allocation::{Allocation, Destination, Operand};
use super::*;
use indexmap::IndexMap;
use smallvec::SmallVec;

enum Key<'s> {
    Name(&'s str),
    Position(usize),
}

struct RecordOperands {
    slots: SmallVec<[(TypeHandle, Operand); 4]>,
    order: Vec<u32>,
}

impl RecordOperands {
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
                let destination = match slot {
                    Some(index) => Some(
                        Destination::reserve(&mut operands.slots, &mut operands.order, index)
                            .ok_or_else(|| internal!("invalid record slot {index}"))?,
                    ),
                    None => {
                        fits &= erased;
                        None
                    }
                };
                writes.push((erased, destination));
            }
            operands.check_required(self.ctx, layout)?;
            drop(definition);
            if fits {
                for ((_, expr), (_, destination)) in fields.zip(writes) {
                    if let Some(field) = destination {
                        let value = self.expression_with(expr, Some(field.ty))?;
                        field
                            .write(&mut operands.slots, value)
                            .ok_or_else(|| internal!("lost reserved record slot"))?;
                    } else {
                        self.discard_function_operand(expr)?;
                    }
                }
                let allocation = self.fit_fields(record, operands)?;
                return Ok(self.allocate_record(record, allocation));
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
        let mut allocation = Allocation::new(values.len());
        for (name, _) in record.deref(self.ctx).fields().to_diag(self.ctx)? {
            let Some((insertion, _, value)) = values.get_full(name.as_str()) else {
                bail_internal!("missing field {name}");
            };
            allocation
                .push(insertion, *value)
                .ok_or_else(|| internal!("invalid placement for record field {name}"))?;
        }
        Ok(self.allocate_record(record, allocation))
    }

    fn fit_fields(
        &mut self,
        record: TypedHandle<RecordType>,
        operands: RecordOperands,
    ) -> Result<Allocation> {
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
        Ok(Allocation { values, order })
    }

    fn allocate_record(
        &mut self,
        record: TypedHandle<RecordType>,
        Allocation { values, order }: Allocation,
    ) -> Value {
        self.mir
            .emit_value(AllocOp::ordered(self.ctx, record, values, order), self.ctx)
    }
}
