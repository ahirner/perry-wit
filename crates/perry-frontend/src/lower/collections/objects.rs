//! `Record<K, V>` dictionaries and closed records: `Object.*`, `in`, `delete`.

use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    /// Lower an object literal `{ k1: v1, ... }` when expected type is `Record<K, V>`.
    pub(crate) fn dict_literal(
        &mut self,
        ctx: &mut Context,
        fields: &[(&str, &'s Expr)],
        v_ty: TypeHandle,
        tuple_rec: TypedHandle<RecordType>,
    ) -> Result<Value> {
        let dict = self.emit_value(ArrayNewOp::new(ctx, tuple_rec.into(), vec![]), ctx);
        for &(name, val_expr) in fields {
            if self.erased_operand(val_expr)? {
                self.discard_function_operand(ctx, val_expr)?;
                continue;
            }
            let k = self.string(ctx, name);
            let v = self.coerced_operand(ctx, val_expr, v_ty)?;
            self.kv_set(ctx, dict, k, v)?;
        }
        Ok(dict)
    }

    /// Dynamic string indexing `rec[key]` on a closed `RecordType`: a dynamic property read
    /// converted to the field type, or to the value union of differing scalar field types.
    pub(crate) fn record_dynamic_get(
        &mut self,
        ctx: &mut Context,
        rec: Value,
        key: Value,
        rec_handle: TypedHandle<RecordType>,
    ) -> Result<Value> {
        let field_ty = match record_uniform_field_type(ctx, rec_handle) {
            Some(uniform) => uniform,
            None => record_field_union(ctx, rec_handle)?,
        };
        let opt_ty = crate::lower::coerce::admitting(ctx, field_ty, perry_mir::Absence::Undefined);
        let value = self.dynamic_property(ctx, rec, key, None)?;
        self.fit(ctx, value, opt_ty)
    }

    pub(super) fn for_in_keys(&mut self, ctx: &mut Context, object: &'s Expr) -> Result<Value> {
        use crate::lower::control_flow::{ArrayOutput, Holes};

        let value = self.expression(ctx, object)?;
        if self.never_values.contains(&value) {
            return Ok(value);
        }
        let ty = perry_mir::present_type(ctx, value.get_type(ctx));
        if let Some(array) = perry_mir::typed::<ArrayType>(ctx, ty) {
            let array = if self.is_optional(ctx, value) {
                let nullish = self.is_nullish(ctx, value)?;
                let element = array.deref(ctx).element();
                self.choose(
                    ctx,
                    ty,
                    nullish,
                    |b, ctx| Ok(b.emit_value(ArrayNewOp::new(ctx, element, vec![]), ctx)),
                    |b, ctx| b.defined(ctx, value),
                )?
            } else {
                value
            };
            let dictionary = dict_entry_types(ctx, ty).is_some();
            return self.collect_items(
                ctx,
                Input::Array(array, Holes::Skip),
                |b, ctx, item, index, _| {
                    let key = if dictionary {
                        b.entry_fields(ctx, item)?[0]
                    } else {
                        b.display(ctx, index)?
                    };
                    Ok(ArrayOutput::Item(key))
                },
            );
        }
        let view = self.box_json(ctx, value)?;
        Ok(self.intrinsic(ctx, Intrinsic::JsonForInKeys, vec![view]))
    }

    /// `key in obj`.
    pub(crate) fn in_operator(
        &mut self,
        ctx: &mut Context,
        prop_expr: &'s Expr,
        obj_expr: &'s Expr,
    ) -> Result<Value> {
        let key = self.expression(ctx, prop_expr)?;
        let key = self.primitive_operand(ctx, key, "string")?;
        let object = self.defined_operand(ctx, obj_expr)?;
        let ty = object.get_type(ctx);
        if ty.deref(ctx).is::<ArrayType>()
            && dict_entry_types(ctx, ty).is_none()
            && key.get_type(ctx).deref(ctx).is::<FP64Type>()
        {
            return Ok(self.emit_value(perry_mir::ArrayPresentOp::new(ctx, object, key), ctx));
        }
        let inherited = self.boolean(ctx, true);
        Ok(self.intrinsic(
            ctx,
            Intrinsic::JsonHasProperty,
            vec![object, key, inherited],
        ))
    }

    /// Delete an array slot, dictionary entry, optional record field or dynamic property.
    pub(super) fn delete_operator(&mut self, ctx: &mut Context, inner: &'s Expr) -> Result<Value> {
        use hir_compat::MemberKey;
        let (object, property) = hir_compat::member(inner).ok_or_else(|| {
            unsupported!("delete operator requires a property or index access on a Record<K, V>")
        })?;
        let mut obj = self.defined_operand(ctx, object)?;
        let mut ty = obj.get_type(ctx);
        let expando = if let Some(record) = perry_mir::typed::<RecordType>(ctx, ty) {
            record.deref(ctx).kind() == RecordKind::Object
                && record.deref(ctx).fields().to_diag(ctx)?.is_empty()
        } else {
            false
        };
        if expando || ty.deref(ctx).is::<ExceptionType>() {
            obj = self.box_json(ctx, obj)?;
            ty = obj.get_type(ctx);
        }
        let dictionary = dict_entry_types(ctx, ty);
        if dictionary.is_some() || ty.deref(ctx).is::<JsonType>() || ty.deref(ctx).is::<ArrayType>()
        {
            let key = match property {
                MemberKey::Computed(index, _) => self.expression(ctx, index)?,
                MemberKey::Named(name, _) => self.string(ctx, name),
            };
            if let Some((key_ty, _, _)) = dictionary {
                self.kv_delete(ctx, obj, key, key_ty)?;
                return Ok(self.boolean(ctx, true));
            }
            let key = self.primitive_operand(ctx, key, "string")?;
            if ty.deref(ctx).is::<ArrayType>() && key.get_type(ctx).deref(ctx).is::<FP64Type>() {
                let present = self.emit_value(perry_mir::ArrayPresentOp::new(ctx, obj, key), ctx);
                let done = self.enter_case(ctx, present);
                self.emit(perry_mir::ArrayHoleOp::new(ctx, obj, key), ctx);
                self.jump(ctx, done);
                self.switch_to(done);
                return Ok(self.boolean(ctx, true));
            }
            return Ok(self.intrinsic(ctx, Intrinsic::JsonDelete, vec![obj, key]));
        }
        if let Some(property) = property.name()
            && let Some(rec) = perry_mir::typed::<RecordType>(ctx, ty)
            && rec.deref(ctx).kind() == RecordKind::Object
        {
            let field_ty = rec.deref(ctx).field(property).map(|(_, t)| t);
            if let Some(field_ty) = field_ty
                && admits_undefined(ctx, field_ty)
            {
                let omitted = self.emit_value(OmittedOp::with_type(ctx, field_ty), ctx);
                self.emit(FieldSetOp::new(ctx, obj, property.to_owned(), omitted), ctx);
                return Ok(self.boolean(ctx, true));
            }
        }
        if property.name().is_none() {
            bail_unsupported!("delete operator is only supported on Record<K, V> dictionary types")
        }
        bail_unsupported!(
            "delete operator is only supported on Record<K, V> dictionary types or optional record fields"
        )
    }
}
