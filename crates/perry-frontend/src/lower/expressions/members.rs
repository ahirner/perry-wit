//! Member access: `object.property`, `object[index]` and `++object.field`.
use super::*;
use crate::engine::types::InstanceId;
use crate::lower::collections::dict_entry_types;

#[derive(Clone, Copy)]
pub(in crate::lower) enum Member<'p> {
    Field(Value, &'p str, usize, TypeHandle),
    Accessor(Value, InstanceId),
}

pub(in crate::lower) enum Assigned<'s> {
    Expression(&'s Expr),
    Value(Value),
}

impl<'s> Assigned<'s> {
    fn lower(
        self,
        b: &mut FunctionBuilder<'s, '_>,
        ctx: &mut Context,
        ty: TypeHandle,
    ) -> Result<Value> {
        match self {
            Self::Expression(expr) => b.expression_with(ctx, expr, Some(ty)),
            Self::Value(value) => Ok(value),
        }
    }
}

impl<'p> Member<'p> {
    pub(in crate::lower) fn field(
        ctx: &Context,
        object: Value,
        name: &'p str,
        kind: Option<RecordKind>,
    ) -> Result<Self> {
        let record = perry_mir::typed::<RecordType>(ctx, object.get_type(ctx))
            .filter(|record| kind.is_none_or(|kind| record.deref(ctx).kind() == kind))
            .ok_or_else(|| unsupported!("property access requires a record"))?;
        let (index, ty) = record.deref(ctx).field(name).ok_or_else(|| {
            diag!(
                codes::TYPE_MISMATCH,
                "property {name} does not exist on this shape (subset rule R1)"
            )
        })?;
        Ok(Self::Field(object, name, index, ty))
    }

    pub(in crate::lower) fn read(
        self,
        b: &mut FunctionBuilder,
        ctx: &mut Context,
    ) -> Result<Value> {
        match self {
            Self::Field(object, name, _, ty) => {
                let get = FieldGetOp::with_type(ctx, object, name.to_owned(), ty).to_diag(ctx)?;
                b.field_read(ctx, get)
            }
            Self::Accessor(object, get) => b
                .call_values(
                    ctx,
                    b.signatures.solved.instance(get)?,
                    std::iter::once(object),
                )?
                .ok_or_else(|| diag!(codes::TYPE_MISMATCH, "class member produced no value")),
        }
    }

    pub(in crate::lower) fn write<'s>(
        self,
        b: &mut FunctionBuilder<'s, '_>,
        ctx: &mut Context,
        rhs: Assigned<'s>,
    ) -> Result<Option<Value>> {
        match self {
            Self::Accessor(object, set) => {
                let signature = b.signatures.solved.instance(set)?;
                let value = if let Some(param) = signature.params.get(1) {
                    Some(rhs.lower(b, ctx, param.base.carrier)?)
                } else {
                    if let Assigned::Expression(expr) = rhs {
                        b.discard_function_operand(ctx, expr)?;
                    }
                    None
                };
                b.call_values(ctx, signature, std::iter::once(object).chain(value))?;
                Ok(value)
            }
            Self::Field(object, name, index, ty) => {
                let value = rhs.lower(b, ctx, ty)?;
                let value = b.fit(ctx, value, ty)?;
                let set = if b
                    .shapes
                    .class_records
                    .get(&object.get_type(ctx))
                    .and_then(|class| class.fields().nth(index))
                    .is_some_and(|(field, _)| hir_compat::private_field(field))
                {
                    FieldSetOp::private
                } else {
                    FieldSetOp::new
                };
                b.emit(set(ctx, object, name.to_owned(), value), ctx);
                Ok(Some(b.bigint_view(ctx, value)))
            }
        }
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    /// `++object.field` and its relatives, on a numeric record field.
    pub(super) fn property_update(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        property: &str,
        op: &BinaryOp,
        prefix: bool,
        (get, set): (Option<InstanceId>, Option<InstanceId>),
    ) -> Result<Value> {
        if let Expr::ClassRef(class_name) = object {
            let id = self.shapes.static_field(object, class_name, property)?;
            return self.update(ctx, id, op, prefix);
        }
        let object = self.defined_operand(ctx, object)?;
        if kind(ctx, object)? == Kind::Json {
            let key = self.string(ctx, property);
            let previous = self.dynamic_property(ctx, object, key, None)?;
            let number = self.intrinsic(ctx, Intrinsic::JsonToNumber, vec![previous]);
            let (old, next) = self.numeric_update(ctx, number, op)?;
            self.dynamic_property(ctx, object, key, Some(next))?;
            return Ok(if prefix { next } else { old });
        }
        let (read, write) = match (get, set) {
            (None, None) => {
                let field = Member::field(ctx, object, property, None)?;
                (field, field)
            }
            (Some(get), Some(set)) => {
                (Member::Accessor(object, get), Member::Accessor(object, set))
            }
            _ => bail_diag!(
                codes::TYPE_MISMATCH,
                "updating {property} requires both a getter and a setter"
            ),
        };
        let previous = read.read(self, ctx)?;
        let (old, next) = self.numeric_update(ctx, previous, op)?;
        write.write(self, ctx, Assigned::Value(next))?;
        Ok(if prefix { next } else { old })
    }

    pub(crate) fn string_length(&mut self, ctx: &mut Context, string: Value) -> Value {
        let length = self.emit_value(StringLenOp::new(ctx, string), ctx);
        self.emit_value(
            NumericCastOp::new(ctx, length, FP64Type::get(ctx).into()),
            ctx,
        )
    }

    pub(in crate::lower) fn member_key(
        &mut self,
        ctx: &mut Context,
        key: hir_compat::MemberKey<'s>,
    ) -> Result<Value> {
        match key {
            hir_compat::MemberKey::Named(name, _) => Ok(self.string(ctx, name)),
            hir_compat::MemberKey::Computed(expr, _) => self.dynamic_operand(ctx, expr),
        }
    }

    pub(in crate::lower) fn read_member(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        value: Value,
        key: hir_compat::MemberKey<'s>,
        getter: Option<InstanceId>,
    ) -> Result<Option<Value>> {
        let result = if let Some(getter) = getter {
            let receiver = self.defined(ctx, value)?;
            self.call_values(
                ctx,
                self.signatures.solved.instance(getter)?,
                std::iter::once(receiver),
            )
        } else {
            match key {
                hir_compat::MemberKey::Named(name, offset) => {
                    self.property_of_value(ctx, object, value, name, offset)
                }
                hir_compat::MemberKey::Computed(index, _) => self.index_get(ctx, value, index),
            }
            .map(Some)
        };
        result.map_err(|e| self.shapes.annotate_member(e, key.offset()))
    }

    pub(in crate::lower) fn dynamic_property(
        &mut self,
        ctx: &mut Context,
        object: Value,
        key: Value,
        assigned: Option<Value>,
    ) -> Result<Value> {
        let object = self.box_json(ctx, object);
        let key = self.box_json(ctx, key);
        let assigned = assigned.map(|v| self.box_json(ctx, v));
        let mut operands = vec![object, key];
        operands.extend(assigned);
        let (name, access) = if assigned.is_some() {
            (
                pliron::ident!("__perry_property_set"),
                Intrinsic::JsonPropertyWrite,
            )
        } else {
            (
                pliron::ident!("__perry_property_get"),
                Intrinsic::JsonPropertyRead,
            )
        };
        if self.shapes.specialization.instances.dispatcher.is_none() {
            return Ok(self.intrinsic(ctx, access, operands));
        }
        let json = JsonType::get(ctx).into();
        if !std::mem::replace(
            &mut self.shapes.property_helpers[usize::from(assigned.is_some())],
            true,
        ) {
            let signature = FunctionType::get(ctx, vec![json; operands.len()], vec![json]);
            let function = FuncOp::new(ctx, name.clone(), signature);
            let args: Vec<_> = function
                .get_entry_block(ctx)
                .deref(ctx)
                .arguments()
                .collect();
            let mut builder = FunctionBuilder::new(
                ctx,
                &function,
                Some(BindingType::plain(json)),
                false,
                self.signatures,
                self.shapes,
            );
            let [object, key, rest @ ..] = args.as_slice() else {
                bail_internal!("missing property receiver or key");
            };
            let result =
                builder.access_property(ctx, *object, *key, rest.first().copied(), access)?;
            builder.emit(ReturnOp::new(ctx, vec![result]), ctx);
            self.shapes
                .module
                .append_operation(ctx, function.get_operation(), 0);
        }
        let call = self.emit(CallOp::new(ctx, name, operands, vec![json]), ctx);
        self.invalidate_global_guards();
        Ok(call.get_operation().deref(ctx).get_result(0))
    }

    fn access_property(
        &mut self,
        ctx: &mut Context,
        object: Value,
        key: Value,
        assigned: Option<Value>,
        access: Intrinsic,
    ) -> Result<Value> {
        let setter = self.boolean(ctx, assigned.is_some());
        let accessor = self.intrinsic(ctx, Intrinsic::JsonAccessor, vec![object, key, setter]);
        let present = self.truthy(ctx, accessor)?;
        self.choose(
            ctx,
            JsonType::get(ctx).into(),
            present,
            |b, ctx| {
                let args = b.packed_values(ctx, assigned.as_slice());
                let result = b.dispatch_packed(ctx, accessor, Some(object), args, false)?;
                Ok(assigned.unwrap_or(result))
            },
            |b, ctx| {
                let mut args = vec![object, key];
                args.extend(assigned);
                Ok(b.intrinsic(ctx, access, args))
            },
        )
    }

    pub(in crate::lower) fn named_property(
        &mut self,
        ctx: &mut Context,
        value: Value,
        name: &str,
    ) -> Result<Value> {
        let key = self.string(ctx, name);
        self.dynamic_property(ctx, value, key, None)
    }

    fn property_of_value(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        value: Value,
        property: &str,
        byte_offset: u32,
    ) -> Result<Value> {
        let value = self.receiver(ctx, value, byte_offset)?;
        let ty = value.get_type(ctx);
        if crate::lower::value_unions::is_value_union(ctx, ty) {
            return self.value_union_member(ctx, value, property);
        }
        Ok(match (kind(ctx, value)?, property) {
            (Kind::Regex, "source" | "flags" | "lastIndex") => {
                let read = match property {
                    "source" => Intrinsic::RegexSource,
                    "flags" => Intrinsic::RegexFlags,
                    _ => Intrinsic::RegexLastIndex,
                };
                self.intrinsic(ctx, read, vec![value])
            }
            (Kind::Url, field) => self.url_field(ctx, value, field)?,
            (Kind::String, "length") => self.string_length(ctx, value),
            (Kind::Array, field) if let Some((k_ty, v_ty, _)) = dict_entry_types(ctx, ty) => {
                let key = self.string(ctx, field);
                self.kv_get(ctx, value, key, k_ty, v_ty)?
            }
            (Kind::Array, "groups" | "index" | "input") => {
                let intrinsic = match property {
                    "groups" => Intrinsic::RegexGroups,
                    "index" => Intrinsic::RegexIndex,
                    _ => Intrinsic::RegexInput,
                };
                let span = self.shapes.locations.member_span(byte_offset);
                self.located_intrinsic(ctx, intrinsic, vec![value], span)
            }
            (Kind::Array, "length") => self.array_length(ctx, value),
            (Kind::Array, "size") => self.collection_size(ctx, value)?,
            (Kind::Settled, field) => {
                let field = match field {
                    "status" => SettledField::Status,
                    "value" => SettledField::Value,
                    "reason" => SettledField::Reason,
                    other => bail_diag!(
                        codes::TYPE_MISMATCH,
                        "settled results have no property {other}"
                    ),
                };
                let op = SettledFieldOp::new(ctx, field, value)
                    .ok_or_else(|| Diagnostic::internal("expected a settled result"))?;
                self.emit_value(op, ctx)
            }
            (Kind::Variant, field) => self.variant_member(ctx, object, value, field)?,
            (Kind::Record, "size") if self.shapes.collection_box(ctx, ty).is_some() => {
                self.collection_size(ctx, value)?
            }
            (Kind::Record, "length") if self.shapes.collection(ctx, ty).is_some() => {
                self.collection_backing_length(ctx, value)?
            }
            (Kind::Record, "length")
                if let Some(record) = perry_mir::typed::<RecordType>(ctx, ty)
                    && record.deref(ctx).kind() == RecordKind::Tuple =>
            {
                let len = record.deref(ctx).fields().to_diag(ctx)?.len();
                self.number(ctx, len as f64)
            }
            (Kind::Record, field) => match Member::field(ctx, value, field, None) {
                Ok(member) => member.read(self, ctx)?,
                Err(_) if self.shapes.locations.is_pattern_key(byte_offset) => {
                    self.absent_literal(ctx, false, None)?
                }
                Err(error) => return Err(error),
            },
            (receiver_kind, property) => {
                if let Some(call) = crate::lower::methods::Call::member(
                    crate::lower::methods::Receiver::Value(receiver_kind),
                    property,
                    None,
                )? {
                    call.lower(self, ctx, value, Some(byte_offset))?
                        .ok_or_else(|| {
                            Diagnostic::new(codes::TYPE_MISMATCH, "properties produce a value")
                        })?
                } else {
                    bail_unsupported!(
                        "property {property} is not supported on {} yet",
                        receiver_kind.label()
                    )
                }
            }
        })
    }

    /// The value of a record field read: `undefined` normalized, 64-bit integers as bigint.
    pub(crate) fn field_read(&mut self, ctx: &mut Context, op: FieldGetOp) -> Result<Value> {
        let loaded = self.emit_value(op, ctx);
        let loaded = self.normalize_optional_read(ctx, loaded)?;
        Ok(self.bigint_view(ctx, loaded))
    }

    /// `object[index]` on arrays, strings, bytes, JSON values and records (literal keys).
    fn index_get(&mut self, ctx: &mut Context, array: Value, index: &'s Expr) -> Result<Value> {
        let array = self.defined(ctx, array)?;
        let ty = array.get_type(ctx);
        match kind(ctx, array)? {
            Kind::String => {
                let index = self.number_operand(ctx, index)?;
                Ok(self.intrinsic(ctx, Intrinsic::StringIndex, vec![array, index]))
            }
            Kind::Bytes => {
                let index = self.number_operand(ctx, index)?;
                Ok(self.intrinsic(ctx, Intrinsic::BytesGet, vec![array, index]))
            }
            Kind::Record if self.shapes.collection(ctx, ty).is_some() => {
                let idx = self.number_operand(ctx, index)?;
                self.collection_view_element_at(ctx, array, idx)
            }
            Kind::Record => {
                let field = match (
                    index,
                    self.shapes
                        .specialization
                        .instances
                        .expressions()
                        .tuple_position(index),
                ) {
                    (Expr::String(name), _) => name.clone(),
                    (_, Some(position)) => format!("_{position}"),
                    _ => {
                        let Some(rec) = perry_mir::typed::<RecordType>(ctx, ty) else {
                            bail_internal!("expected a record for dynamic index");
                        };
                        let key = self.dynamic_operand(ctx, index)?;
                        return self.record_dynamic_get(ctx, array, key, rec);
                    }
                };
                let op = FieldGetOp::new(ctx, array, field.clone())
                    .map_err(|_| diag!(codes::TYPE_MISMATCH, "record has no field {field}"))?;
                self.field_read(ctx, op)
            }
            Kind::Array => {
                if let Some((k_ty, v_ty, _)) = dict_entry_types(ctx, ty) {
                    let key = self.expression_with(ctx, index, Some(k_ty))?;
                    return self.kv_get(ctx, array, key, k_ty, v_ty);
                }
                let index = self.index(ctx, index)?;
                let op = ArrayGetOp::new(ctx, array, index).to_diag(ctx)?;
                let val = self.emit_value(op, ctx);
                Ok(val)
            }
            _ => bail_unsupported!("indexing is only supported on arrays so far"),
        }
    }
}
