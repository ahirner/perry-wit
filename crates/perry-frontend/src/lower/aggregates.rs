//! Arrays and records: literals, element and field writes.
mod records;

use super::*;
use perry_mir::join::NoConsensus;

impl<'s> FunctionBuilder<'s, '_> {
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
            (Data, [obj, key, value]) => {
                self.define_member(ctx, *obj, *key, *value, None, ENUMERABLE)
            }
            (Accessor, [obj, key, get, set]) => {
                if self.shapes.specialization.flags.reads_function_name {
                    let get_prefix = self.i32(ctx, 1);
                    let set_prefix = self.i32(ctx, 2);
                    self.intrinsic_void(
                        ctx,
                        VoidIntrinsic::JsonSetFunctionName,
                        vec![*get, *key, get_prefix],
                    );
                    self.intrinsic_void(
                        ctx,
                        VoidIntrinsic::JsonSetFunctionName,
                        vec![*set, *key, set_prefix],
                    );
                }
                self.define_member(ctx, *obj, *key, *get, Some(*set), ENUMERABLE);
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
                        VoidIntrinsic::JsonSetFunctionName,
                        vec![*value, *key, zero],
                    );
                }
            }
            _ => bail_internal!("invalid object literal operation"),
        }
        Ok(None)
    }

    /// Define `key` on `object` with the member `flags` of `perry_mir::property_flags`.
    pub(super) fn define_member(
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
            VoidIntrinsic::JsonDefine,
            vec![object, key, value, setter, flags],
        );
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

    pub(super) fn array_constructor(
        &mut self,
        ctx: &mut Context,
        args: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if expected.is_some_and(|ty| present_type(ctx, ty).deref(ctx).is::<JsonType>()) {
            let json: TypeHandle = JsonType::get(ctx).into();
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                values.push(self.dynamic_operand(ctx, arg)?);
            }
            let packed = self.emit_value(ArrayNewOp::new(ctx, json, values), ctx);
            return Ok(self.intrinsic(ctx, Intrinsic::JsonArrayConstruct, vec![packed]));
        }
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
        let kind = Kind::of(ctx, present_type(ctx, value.get_type(ctx)));
        let single = |b: &mut Self, ctx: &mut Context| -> Result<()> {
            let item = b.fit(ctx, value, element)?;
            b.emit(ArrayPushOp::new(ctx, array, item), ctx);
            Ok(())
        };
        if matches!(kind, Some(Kind::Number | Kind::Json | Kind::ValueUnion))
            || self.is_optional(ctx, value)
        {
            let length = self.intrinsic(ctx, Intrinsic::ArrayConstructorLength, vec![value]);
            if kind != Some(Kind::Number) || self.is_optional(ctx, value) {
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
        if expected.is_some_and(|ty| present_type(ctx, ty).deref(ctx).is::<JsonType>()) {
            let json: TypeHandle = JsonType::get(ctx).into();
            let mut values = Vec::with_capacity(items.len());
            for item in items {
                values.push(self.dynamic_operand(ctx, item)?);
            }
            if values.len() == 1 {
                let empty = self.emit_value(ArrayNewOp::new(ctx, json, vec![]), ctx);
                let array = self.intrinsic(ctx, Intrinsic::JsonArrayConstruct, vec![empty]);
                let packed = self.emit_value(ArrayNewOp::new(ctx, json, values), ctx);
                self.intrinsic(ctx, Intrinsic::JsonArrayPush, vec![array, packed]);
                return Ok(array);
            }
            let packed = self.emit_value(ArrayNewOp::new(ctx, json, values), ctx);
            return Ok(self.intrinsic(ctx, Intrinsic::JsonArrayConstruct, vec![packed]));
        }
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
        let element = if let Some(declared) = element {
            declared
        } else {
            let inferred = match perry_mir::common_carrier(ctx, &values) {
                Ok(ty) => ty,
                Err(NoConsensus::Mixed) => {
                    let fields = values.iter().map(|v| v.get_type(ctx));
                    let record = self
                        .shapes
                        .positional_record(ctx, RecordKind::Tuple, fields)?;
                    return Ok(self.emit_value(AllocOp::new(ctx, record, values), ctx));
                }
                Err(NoConsensus::Empty) => bail_diag!(
                    codes::MISSING_TYPE_ANNOTATION,
                    "an empty array literal needs a declared element type"
                ),
            };
            for value in &mut values {
                *value = self.fit(ctx, *value, inferred)?;
            }
            inferred
        };
        Ok(self.emit_value(ArrayNewOp::new(ctx, element, values), ctx))
    }

    pub(super) fn append_slot(
        &mut self,
        ctx: &mut Context,
        array: Value,
        value: &'s Expr,
    ) -> Result<()> {
        let element = self.array_element(ctx, array)?;
        let value = self.coerced_operand(ctx, value, element)?;
        self.emit(ArrayPushOp::new(ctx, array, value), ctx);
        Ok(())
    }

    /// `array.length = value`, as ArraySetLength runs it once a frozen array's read-only
    /// length let the write through: the runtime shortens the array, and holes extend it.
    pub(super) fn set_array_length(
        &mut self,
        ctx: &mut Context,
        array: Value,
        assigned: Value,
    ) -> Result<()> {
        if self.shapes.specialization.freezes_objects {
            let (yes, no) = (self.boolean(ctx, true), self.boolean(ctx, false));
            self.intrinsic_void(ctx, VoidIntrinsic::CheckMutable, vec![array, yes, no]);
        }
        // ArraySetLength asks for ToUint32 and then ToNumber. A guest valueOf
        // can return different values on those calls.
        let first = self.primitive_operand(ctx, assigned, "number")?;
        let number = self.convert_number(ctx, first, Intrinsic::JsonToNumber)?;
        let number = if first == assigned {
            number
        } else {
            let zero = self.number(ctx, 0.0);
            let length = self.intrinsic(ctx, Intrinsic::ShiftRightUnsigned, vec![number, zero]);
            let second = self.primitive_operand(ctx, assigned, "number")?;
            let again = self.convert_number(ctx, second, Intrinsic::JsonToNumber)?;
            let valid = self.compare(ctx, CompareKind::Eq, length, again);
            self.choose(
                ctx,
                number.get_type(ctx),
                valid,
                |_, _| Ok(length),
                |b, ctx| Ok(b.number(ctx, f64::NAN)),
            )?
        };
        let length = self.intrinsic(ctx, Intrinsic::ArraySetLength, vec![array, number]);
        let current = self.array_length(ctx, array);
        let grows = self.compare(ctx, CompareKind::Gt, length, current);
        let done = self.enter_case(ctx, grows);
        let one = self.number(ctx, 1.0);
        let last = self.binary(ctx, BinaryKind::Sub, length, one);
        self.emit(perry_mir::ArrayHoleOp::new(ctx, array, last), ctx);
        self.jump(ctx, done);
        self.switch_to(done);
        Ok(())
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
