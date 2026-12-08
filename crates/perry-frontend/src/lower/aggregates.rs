//! Arrays and records: literals, element and field writes.
mod records;

use super::*;
use expressions::{Assigned, Member};

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn set_byte_index(
        &mut self,
        ctx: &mut Context,
        bytes: Value,
        index: &'s Expr,
        value: &'s Expr,
    ) -> Result<Value> {
        let index = self.number_operand(ctx, index)?;
        let value = self.number_operand(ctx, value)?;
        self.intrinsic_void(ctx, Intrinsic::BytesSet, vec![bytes, index, value]);
        Ok(value)
    }

    pub(super) fn literal_operation(
        &mut self,
        ctx: &mut Context,
        op: hir_compat::LiteralOp,
        args: &'s [Expr],
    ) -> Result<Option<Value>> {
        use hir_compat::LiteralOp::*;
        let values = self.dynamic_arguments(ctx, args)?;
        match (op, values.as_slice()) {
            (Key, [key]) => return self.property_key(ctx, *key).map(Some),
            (Data, [obj, key, value]) => self.define_member(ctx, *obj, *key, *value, None, true),
            (Accessor, [obj, key, get, set]) => {
                if self.shapes.specialization.flags.reads_function_name {
                    let get_prefix = self.i32(ctx, 1);
                    let set_prefix = self.i32(ctx, 2);
                    self.intrinsic_void(
                        ctx,
                        Intrinsic::JsonSetFunctionName,
                        vec![*get, *key, get_prefix],
                    );
                    self.intrinsic_void(
                        ctx,
                        Intrinsic::JsonSetFunctionName,
                        vec![*set, *key, set_prefix],
                    );
                }
                self.define_member(ctx, *obj, *key, *get, Some(*set), true);
            }
            (Spread, [obj, source]) => self.copy_properties(ctx, *obj, *source, &[])?,
            (Prototype, [obj, proto]) => {
                self.intrinsic(ctx, Intrinsic::JsonSetPrototype, vec![*obj, *proto]);
            }
            (InferName, [key, value]) => {
                if self.shapes.specialization.flags.reads_function_name {
                    let zero = self.i32(ctx, 0);
                    self.intrinsic_void(
                        ctx,
                        Intrinsic::JsonSetFunctionName,
                        vec![*value, *key, zero],
                    );
                }
            }
            _ => bail_internal!("invalid object literal operation"),
        }
        Ok(None)
    }

    pub(super) fn define_member(
        &mut self,
        ctx: &mut Context,
        object: Value,
        key: Value,
        value: Value,
        setter: Option<Value>,
        enumerable: bool,
    ) {
        let flags = u32::from(enumerable) * perry_mir::property_flags::ENUMERABLE;
        self.define(ctx, object, key, value, setter, flags);
    }

    /// Define `key` on `object` with the member `flags` of `perry_mir::property_flags`.
    pub(super) fn define(
        &mut self,
        ctx: &mut Context,
        object: Value,
        key: Value,
        value: Value,
        setter: Option<Value>,
        flags: u32,
    ) {
        let flags = flags | (u32::from(setter.is_some()) * perry_mir::property_flags::ACCESSOR);
        let setter =
            setter.unwrap_or_else(|| self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]));
        let flags = self.i32(ctx, flags.into());
        self.intrinsic_void(
            ctx,
            Intrinsic::JsonDefine,
            vec![object, key, value, setter, flags],
        );
    }

    /// Lower `array[index] = value` for arrays and tuples.
    pub(super) fn set_index(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        index: &'s Expr,
        value: &'s Expr,
    ) -> Result<Value> {
        let array = self.defined_operand(ctx, object)?;
        if array.get_type(ctx).deref(ctx).is::<BytesType>() {
            return self.set_byte_index(ctx, array, index, value);
        }
        if let Some(record) = perry_mir::typed::<RecordType>(ctx, array.get_type(ctx))
            && record.deref(ctx).kind() == RecordKind::Tuple
        {
            let position = hir_compat::tuple_position(index)
                .ok_or_else(|| unsupported!("tuples require literal positions"))?;
            return Member::field(ctx, array, &format!("_{position}"), None)?
                .write(self, ctx, Assigned::Expression(value))?
                .ok_or_else(|| internal!("missing tuple field value"));
        }
        // An object names the field of a numeric key by the key's string.
        if perry_mir::typed::<RecordType>(ctx, array.get_type(ctx)).is_some()
            && self.shapes.collection(ctx, array.get_type(ctx)).is_none()
            && let Some(position) =
                (self.shapes.specialization.instances.expressions()).tuple_position(index)
        {
            return Member::field(ctx, array, &position.to_string(), None)?
                .write(self, ctx, Assigned::Expression(value))?
                .ok_or_else(|| internal!("missing field value"));
        }
        ensure_unsupported!(
            kind(ctx, array)? == Kind::Array,
            "computed property keys are only supported on arrays (subset rule R1)"
        );
        if let Some((k_ty, v_ty, _)) =
            crate::lower::collections::dict_entry_types(ctx, array.get_type(ctx))
        {
            let key = self.coerced_operand(ctx, index, k_ty)?;
            let val = self.coerced_operand(ctx, value, v_ty)?;
            self.kv_set(ctx, array, key, val)?;
            return Ok(val);
        }
        let element = self.array_element(ctx, array)?;
        let index = self.index(ctx, index)?;
        let value = self.coerced_operand(ctx, value, element)?;
        self.emit(ArraySetOp::new(ctx, array, index, value), ctx);
        Ok(value)
    }

    pub(super) fn capture_field(
        &mut self,
        ctx: &mut Context,
        value: Value,
        slot: usize,
    ) -> Result<Value> {
        let record = perry_mir::typed::<RecordType>(ctx, value.get_type(ctx))
            .ok_or_else(|| internal!("expected a capture record"))?;
        let name = record
            .deref(ctx)
            .fields()
            .to_diag(ctx)?
            .get(slot)
            .ok_or_else(|| internal!("missing capture slot {slot}"))?
            .0
            .clone();
        let op = FieldGetOp::new(ctx, value, name).to_diag(ctx)?;
        self.field_read(ctx, op)
    }

    pub(super) fn record_field(
        &mut self,
        ctx: &mut Context,
        value: Value,
        name: &str,
    ) -> Result<Value> {
        let op = FieldGetOp::new(ctx, value, name.to_owned()).to_diag(ctx)?;
        self.field_read(ctx, op)
    }

    pub(super) fn set_field(
        &mut self,
        ctx: &mut Context,
        object: &'s Expr,
        field: &str,
        value: &'s Expr,
        setter: Option<crate::engine::types::InstanceId>,
    ) -> Result<Option<Value>> {
        if let Expr::ClassRef(class_name) = object {
            return self
                .local_set(
                    ctx,
                    self.shapes.static_field(object, class_name, field)?,
                    value,
                )
                .map(Some);
        }
        let (record, private) = self.assigned_receiver(ctx, object)?;
        if kind(ctx, record)? == Kind::Json {
            let key = self.string(ctx, field);
            let value = self.dynamic_operand(ctx, value)?;
            self.private_write(ctx, record, private)?;
            return self
                .dynamic_property(ctx, record, key, Some(value))
                .map(Some);
        }
        // A dictionary is an array of entries whose `length` is an entry like any other.
        if kind(ctx, record)? == Kind::Array
            && field == "length"
            && crate::lower::collections::dict_entry_types(ctx, record.get_type(ctx)).is_none()
        {
            return self.set_array_length(ctx, record, value).map(Some);
        }
        if kind(ctx, record)? == Kind::Regex && field == "lastIndex" {
            let value = self.expression(ctx, value)?;
            self.intrinsic_void(ctx, Intrinsic::RegexSetLastIndex, vec![record, value]);
            return Ok(Some(value));
        }
        if let Some(id) = setter {
            return Member::Accessor(record, id).write(self, ctx, Assigned::Expression(value));
        }
        let record = if crate::lower::value_unions::is_value_union(ctx, record.get_type(ctx)) {
            let payload = perry_mir::VariantType::of(ctx, record.get_type(ctx))
                .to_diag(ctx)?
                .case("object")
                .flatten()
                .ok_or_else(|| {
                    diag!(
                        codes::TYPE_MISMATCH,
                        "property write requires a record alternative"
                    )
                })?;
            self.emit_value(perry_mir::VariantPayloadOp::new(ctx, record, payload), ctx)
        } else {
            record
        };

        if let Some((_, v_ty, _)) =
            crate::lower::collections::dict_entry_types(ctx, record.get_type(ctx))
        {
            let key = self.string(ctx, field);
            let val = self.coerced_operand(ctx, value, v_ty)?;
            self.kv_set(ctx, record, key, val)?;
            return Ok(Some(val));
        }
        // A built-in value keeps no own property besides those above.
        let builtin = match perry_mir::typed::<RecordType>(ctx, record.get_type(ctx)) {
            Some(shape) => match shape.deref(ctx).kind() {
                RecordKind::Object => None,
                RecordKind::Callable => Some("function"),
                RecordKind::Map => Some("Map"),
                RecordKind::Set => Some("Set"),
                RecordKind::Tuple
                | RecordKind::DictionaryEntry
                | RecordKind::MapEntry
                | RecordKind::SetEntry => Some("tuple"),
                RecordKind::ArrayKeys
                | RecordKind::ArrayValues
                | RecordKind::ArrayEntries
                | RecordKind::MapKeys
                | RecordKind::MapValues
                | RecordKind::MapEntries
                | RecordKind::SetValues
                | RecordKind::SetEntries => Some("iterator"),
            },
            None => Some(kind(ctx, record)?.label()),
        };
        if let Some(builtin) = builtin {
            bail_unsupported!("own properties of a statically typed {builtin} are not supported");
        }
        Member::field(ctx, record, field, Some(RecordKind::Object))?.write(
            self,
            ctx,
            Assigned::Expression(value),
        )
    }

    pub(super) fn array_constructor(
        &mut self,
        ctx: &mut Context,
        args: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let [arg] = args else {
            return self.array_literal(ctx, args, expected);
        };
        let array = self.array_literal(ctx, &[], expected)?;
        let value = self.expression(ctx, arg)?;
        self.initialize_single_array(ctx, array, value)
    }

    pub(super) fn initialize_single_array(
        &mut self,
        ctx: &mut Context,
        array: Value,
        value: Value,
    ) -> Result<Value> {
        let element = self.array_element(ctx, array)?;
        let kind = kind(ctx, value)?;
        let single = |b: &mut Self, ctx: &mut Context| -> Result<()> {
            let item = b.fit(ctx, value, element)?;
            b.emit(ArrayPushOp::new(ctx, array, item), ctx);
            Ok(())
        };
        if matches!(kind, Kind::Number | Kind::Json | Kind::ValueUnion)
            || self.is_optional(ctx, value)
        {
            let length = self.intrinsic(ctx, Intrinsic::ArrayConstructorLength, vec![value]);
            if kind != Kind::Number || self.is_optional(ctx, value) {
                let zero = self.number(ctx, 0.0);
                let scalar = self.compare(ctx, CompareKind::Lt, length, zero);
                let done = self.enter_case(ctx, scalar);
                single(self, ctx)?;
                self.jump(ctx, done);
                self.switch_to(done);
            }
            self.iterate(
                ctx,
                super::control_flow::Input::UndefinedCount(length),
                |b, ctx, _, index, _, _| {
                    b.emit(perry_mir::ArrayHoleOp::new(ctx, array, index), ctx);
                    Ok(())
                },
            )?;
        } else {
            single(self, ctx)?;
        }
        Ok(array)
    }

    pub(super) fn array_literal(
        &mut self,
        ctx: &mut Context,
        items: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let element = expected
            .and_then(|ty| perry_mir::typed::<ArrayType>(ctx, present_type(ctx, ty)))
            .map(|array| array.deref(ctx).element());
        let mut values = Vec::with_capacity(items.len());
        for item in items {
            let value = self.expression_with(ctx, item, element)?;
            let value = match element {
                Some(element) => self.fit(ctx, value, element)?,
                None => value,
            };
            values.push(value);
        }
        let element = match (element, values.split_first()) {
            (Some(element), _) => element,
            (None, Some((first, rest))) => {
                let first = first.get_type(ctx);
                let inner = present_type(ctx, first);
                let mut states = absence(ctx, first);
                let mut uniform = true;
                for value in rest {
                    let ty = value.get_type(ctx);
                    if present_type(ctx, ty) != inner {
                        uniform = false;
                        break;
                    }
                    states = perry_mir::Absence::join_optional(states, absence(ctx, ty));
                }
                if !uniform {
                    let fields = values.iter().map(|v| v.get_type(ctx));
                    let record = self
                        .shapes
                        .positional_record(ctx, RecordKind::Tuple, fields)?;
                    return Ok(self.emit_value(AllocOp::new(ctx, record, values), ctx));
                }
                states.map_or(inner, |states| {
                    perry_mir::OptionalType::get_with(ctx, inner, states).into()
                })
            }
            (None, None) => bail_diag!(
                codes::MISSING_TYPE_ANNOTATION,
                "an empty array literal needs a declared element type"
            ),
        };
        let values = values
            .into_iter()
            .map(|v| self.fit(ctx, v, element))
            .collect::<Result<_>>()?;
        Ok(self.emit_value(ArrayNewOp::new(ctx, element, values), ctx))
    }

    /// Lower `array.push(…values)`, evaluating and coercing every argument to the element type
    /// before the first push and returning the new length.
    pub(super) fn push_values(
        &mut self,
        ctx: &mut Context,
        array: Value,
        values: &'s [Expr],
    ) -> Result<Value> {
        let element = self.array_element(ctx, array)?;
        let values = values
            .iter()
            .map(|value| self.coerced_operand(ctx, value, element))
            .collect::<Result<Vec<_>>>()?;
        for value in values {
            self.emit(ArrayPushOp::new(ctx, array, value), ctx);
        }
        Ok(self.array_length(ctx, array))
    }

    /// `array.length = value`, as ArraySetLength runs it once a frozen array's read-only
    /// length let the write through: the runtime shortens the array, and holes extend it.
    fn set_array_length(
        &mut self,
        ctx: &mut Context,
        array: Value,
        value: &'s Expr,
    ) -> Result<Value> {
        let assigned = self.expression(ctx, value)?;
        if self.shapes.specialization.freezes_objects {
            let (overwrites, removes) = (self.boolean(ctx, true), self.boolean(ctx, false));
            self.check_mutable(ctx, array, overwrites, removes);
        }
        let number = self.require_number(ctx, assigned)?;
        let length = self.intrinsic(ctx, Intrinsic::ArraySetLength, vec![array, number]);
        let current = self.array_length(ctx, array);
        let grows = self.compare(ctx, CompareKind::Gt, length, current);
        let done = self.enter_case(ctx, grows);
        let one = self.number(ctx, 1.0);
        let last = self.binary(ctx, BinaryKind::Sub, length, one);
        self.emit(perry_mir::ArrayHoleOp::new(ctx, array, last), ctx);
        self.jump(ctx, done);
        self.switch_to(done);
        Ok(assigned)
    }

    /// `array.length` as a number.
    pub(super) fn array_length(&mut self, ctx: &mut Context, array: Value) -> Value {
        let length = self.emit_value(ArrayLenOp::new(ctx, array), ctx);
        self.emit_value(
            NumericCastOp::new(ctx, length, FP64Type::get(ctx).into()),
            ctx,
        )
    }
}
