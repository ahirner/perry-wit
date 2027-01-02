//! Arrays and records: literals, element and field writes.
mod literal;
mod records;

use super::*;
use crate::engine::Observation;

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn literal_operation(
        &mut self,
        op: hir_compat::LiteralOp,
        args: &'s [Expr],
    ) -> Result<Option<Value>> {
        use hir_compat::LiteralOp::*;
        let values = self.dynamic_arguments(args)?;
        match (op, values.as_slice()) {
            (Key, [key]) => return self.property_key(*key).map(Some),
            (Data, [obj, key, value]) => self.define_member(*obj, *key, *value, None, ENUMERABLE),
            (Accessor, [obj, key, get, set]) => {
                if self
                    .definitions
                    .plan
                    .flags
                    .observes(Observation::FunctionName)
                {
                    let get_prefix = self.mir.i32(self.ctx, 1);
                    let set_prefix = self.mir.i32(self.ctx, 2);
                    self.intrinsic_void(
                        VoidIntrinsic::JsonSetFunctionName,
                        vec![*get, *key, get_prefix],
                    );
                    self.intrinsic_void(
                        VoidIntrinsic::JsonSetFunctionName,
                        vec![*set, *key, set_prefix],
                    );
                }
                self.define_member(*obj, *key, *get, Some(*set), ENUMERABLE);
            }
            (Spread, [obj, source]) => self.copy_properties(*obj, *source, &[])?,
            (Prototype, [obj, proto]) => {
                self.intrinsic(Intrinsic::JsonSetPrototype, vec![*obj, *proto]);
            }
            (InferName, [key, value]) => {
                if self
                    .definitions
                    .plan
                    .flags
                    .observes(Observation::FunctionName)
                {
                    let zero = self.mir.i32(self.ctx, 0);
                    self.intrinsic_void(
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
        object: Value,
        key: Value,
        value: Value,
        setter: Option<Value>,
        flags: u32,
    ) {
        let flags = flags | (u32::from(setter.is_some()) * perry_mir::property_flags::ACCESSOR);
        let setter = setter.unwrap_or_else(|| self.intrinsic(Intrinsic::JsonUndefined, vec![]));
        let flags = self.mir.i32(self.ctx, flags.into());
        self.intrinsic_void(
            VoidIntrinsic::JsonDefine,
            vec![object, key, value, setter, flags],
        );
    }

    pub(super) fn capture_field(&mut self, value: Value, slot: usize) -> Result<Value> {
        let op = FieldGetOp::indexed(self.ctx, value, slot).to_diag(self.ctx)?;
        self.field_read(op)
    }

    /// The type of a property that an object does not store.
    pub(super) fn unstored(&self, object: Value, property: &str) -> Option<TypeHandle> {
        let record = perry_mir::typed::<RecordType>(self.ctx, object.get_type(self.ctx))?;
        let record = record.deref(self.ctx);
        let unstored = record.kind() == RecordKind::Object && record.field(property).is_none();
        let known = record.property(property).map(|property| property.ty);
        unstored.then(|| known.unwrap_or_else(|| void_type(self.ctx)))
    }

    /// Read a property that the object does not store.
    pub(super) fn known_property(
        &mut self,
        object: Value,
        property: &str,
        ty: TypeHandle,
    ) -> Result<Value> {
        let get = FieldGetOp::with_type(self.ctx, object, property.to_owned(), ty);
        let get = get.to_diag(self.ctx)?;
        Ok(self.mir.emit_value(get, self.ctx))
    }

    pub(super) fn record_field(&mut self, value: Value, name: &str) -> Result<Value> {
        let op = FieldGetOp::new(self.ctx, value, name.to_owned()).to_diag(self.ctx)?;
        self.field_read(op)
    }

    pub(super) fn array_constructor(
        &mut self,
        args: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if expected.is_some_and(|ty| present_type(self.ctx, ty).deref(self.ctx).is::<JsonType>()) {
            let json: TypeHandle = JsonType::get(self.ctx).into();
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                values.push(self.dynamic_operand(arg)?);
            }
            let packed = self
                .mir
                .emit_value(ArrayNewOp::new(self.ctx, json, values), self.ctx);
            return Ok(self.intrinsic(Intrinsic::JsonArrayConstruct, vec![packed]));
        }
        let [arg] = args else {
            return self.array_literal(args, expected);
        };
        let array = self.array_literal(&[], expected)?;
        let value = self.expression(arg)?;
        self.initialize_single_array(array, value)
    }

    pub(super) fn initialize_single_array(&mut self, array: Value, value: Value) -> Result<Value> {
        let element = self.mir.array_element(self.ctx, array)?;
        let kind = Kind::of(self.ctx, present_type(self.ctx, value.get_type(self.ctx)));
        let single = |b: &mut Self| -> Result<()> {
            let item = b.fit(value, element)?;
            b.mir.emit(ArrayPushOp::new(b.ctx, array, item), b.ctx);
            Ok(())
        };
        if matches!(kind, Some(Kind::Number | Kind::Json | Kind::ValueUnion))
            || self.is_optional(value)
        {
            let length = self.intrinsic(Intrinsic::ArrayConstructorLength, vec![value]);
            if kind != Some(Kind::Number) || self.is_optional(value) {
                let zero = self.mir.number(self.ctx, 0.0);
                let scalar = self.mir.compare(self.ctx, CompareKind::Lt, length, zero);
                let done = self.mir.enter_case(self.ctx, scalar);
                single(self)?;
                self.mir.jump(self.ctx, done);
                self.mir.switch_to(done);
            }
            self.extend_with_holes(array, length);
        } else {
            single(self)?;
        }
        Ok(array)
    }

    pub(super) fn array_literal(
        &mut self,
        items: &'s [Expr],
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        if expected.is_some_and(|ty| present_type(self.ctx, ty).deref(self.ctx).is::<JsonType>()) {
            let json: TypeHandle = JsonType::get(self.ctx).into();
            let mut values = Vec::with_capacity(items.len());
            for item in items {
                values.push(self.dynamic_operand(item)?);
            }
            if values.len() == 1 {
                let empty = self
                    .mir
                    .emit_value(ArrayNewOp::new(self.ctx, json, vec![]), self.ctx);
                let array = self.intrinsic(Intrinsic::JsonArrayConstruct, vec![empty]);
                self.append_dynamic(array, values);
                return Ok(array);
            }
            let packed = self
                .mir
                .emit_value(ArrayNewOp::new(self.ctx, json, values), self.ctx);
            return Ok(self.intrinsic(Intrinsic::JsonArrayConstruct, vec![packed]));
        }
        let element = expected
            .and_then(|ty| perry_mir::typed::<ArrayType>(self.ctx, present_type(self.ctx, ty)))
            .map(|array| array.deref(self.ctx).element())
            .ok_or_else(|| {
                Diagnostic::new(
                    codes::MISSING_TYPE_ANNOTATION,
                    "an empty array literal needs a declared element type",
                )
            })?;
        let mut values = Vec::with_capacity(items.len());
        for item in items {
            let value = self.expression_with(item, Some(element))?;
            values.push(self.fit(value, element)?);
        }
        Ok(self
            .mir
            .emit_value(ArrayNewOp::new(self.ctx, element, values), self.ctx))
    }

    fn append_dynamic(&mut self, array: Value, values: Vec<Value>) {
        let packed = self.mir.emit_value(
            ArrayNewOp::new(self.ctx, JsonType::get(self.ctx).into(), values),
            self.ctx,
        );
        self.intrinsic(Intrinsic::JsonArrayPush, vec![array, packed]);
    }

    pub(super) fn append_slot(&mut self, array: Value, value: &'s Expr) -> Result<()> {
        if array.get_type(self.ctx).deref(self.ctx).is::<JsonType>() {
            let value = self.dynamic_operand(value)?;
            self.append_dynamic(array, vec![value]);
            return Ok(());
        }
        let element = self.mir.array_element(self.ctx, array)?;
        let value = self.coerced_operand(value, element)?;
        self.mir
            .emit(ArrayPushOp::new(self.ctx, array, value), self.ctx);
        Ok(())
    }

    pub(super) fn set_array_length(&mut self, array: Value, assigned: Value) -> Result<()> {
        // A guest conversion can change the length descriptor between Set and DefineOwnProperty.
        if !matches!(
            Kind::of(self.ctx, assigned.get_type(self.ctx)),
            Some(Kind::Number | Kind::Boolean | Kind::String)
        ) {
            let key = self.mir.string(self.ctx, "length");
            self.dynamic_property(array, key, Some(assigned))?;
            return Ok(());
        }
        let number = self.convert_number(assigned, Intrinsic::JsonToNumber)?;
        let element = present_type(self.ctx, self.mir.array_element(self.ctx, array)?);
        let references = self
            .mir
            .boolean(self.ctx, perry_mir::is_reference_type(self.ctx, element));
        let length = self.intrinsic(Intrinsic::ArraySetLength, vec![array, number, references]);
        self.extend_with_holes(array, length);
        Ok(())
    }

    fn extend_with_holes(&mut self, array: Value, length: Value) {
        let current = self.mir.array_length(self.ctx, array);
        let grows = self.mir.compare(self.ctx, CompareKind::Gt, length, current);
        let done = self.mir.enter_case(self.ctx, grows);
        let one = self.mir.number(self.ctx, 1.0);
        let last = self.mir.binary(self.ctx, BinaryKind::Sub, length, one);
        self.mir
            .emit(perry_mir::ArrayHoleOp::new(self.ctx, array, last), self.ctx);
        self.mir.jump(self.ctx, done);
        self.mir.switch_to(done);
    }
}
