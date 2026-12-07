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

    /// Closed-record enumeration shares presence checks and value normalization.
    pub(super) fn object_members(
        &mut self,
        ctx: &mut Context,
        obj_expr: &'s Expr,
        method: IteratorMethod,
    ) -> Result<Value> {
        let obj = self.defined_operand(ctx, obj_expr)?;
        let ty = obj.get_type(ctx);
        use crate::lower::control_flow::{ArrayOutput, Holes};
        if ty.deref(ctx).is::<ArrayType>() {
            let dictionary = dict_entry_types(ctx, ty).is_some();
            return self.collect_items(
                ctx,
                Input::Array(obj, Holes::Skip),
                |b, ctx, item, index, _| {
                    let fields = if dictionary {
                        b.entry_fields(ctx, item)?
                    } else {
                        [b.display(ctx, index)?, item]
                    };
                    method
                        .project(fields)
                        .into_value(b, ctx)
                        .map(ArrayOutput::Item)
                },
            );
        }
        let record = perry_mir::typed::<RecordType>(ctx, ty);
        if !ty.deref(ctx).is::<JsonType>()
            && !ty.deref(ctx).is::<perry_mir::DataViewType>()
            && record.is_none()
        {
            bail_unsupported!(
                "Object.{} requires a Record, object shape, or JSON value",
                method.name()
            );
        }
        let view = self.fit(ctx, obj, JsonType::get(ctx).into())?;
        if method == IteratorMethod::Keys {
            return Ok(self.intrinsic(ctx, Intrinsic::JsonKeys, vec![view]));
        }
        // Snapshot all own string keys per ECMAScript EnumerableOwnProperties so a getter that
        // flips a later property's enumerability (in either direction) is observed accurately.
        let keys = self.intrinsic(ctx, Intrinsic::JsonNames, vec![view]);
        let element = record.map(|rec| record_uniform_field_type(ctx, rec).ok_or_else(|| unsupported!(
            "Object.{} on a closed record requires all fields to share a uniform value type", method.name()
        ))).transpose()?;
        self.collect_items(
            ctx,
            Input::Array(keys, Holes::Skip),
            |b, ctx, key, _, next| {
                let boxed_key = b.box_json(ctx, key);
                let still_enum = b.intrinsic(
                    ctx,
                    Intrinsic::JsonEnumerableProperty,
                    vec![view, boxed_key],
                );
                let read = b.new_block(ctx, "own_enumerable");
                b.branch(ctx, still_enum, read, next);
                b.switch_to(read);
                let mut value = b.dynamic_property(ctx, view, key, None)?;
                if let Some(ty) = element {
                    value = b.fit(ctx, value, ty)?;
                }
                method
                    .project([key, value])
                    .into_value(b, ctx)
                    .map(ArrayOutput::Item)
            },
        )
    }

    /// `Object.fromEntries(entries)`.
    pub(super) fn object_from_entries(
        &mut self,
        ctx: &mut Context,
        entries_expr: &'s Expr,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        let entries_val = self.expression_with(ctx, entries_expr, expected)?;
        let entries_val = self.defined(ctx, entries_val)?;
        let (k_ty, v_ty) = self
            .shapes
            .iterable_kv_types(ctx, entries_val.get_type(ctx))
            .or_else(|| expected.and_then(|e| self.shapes.iterable_kv_types(ctx, e)))
            .ok_or_else(|| {
                Diagnostic::new(
                    codes::TYPE_MISMATCH,
                    "Object.fromEntries requires an iterable of [key, value] pairs",
                )
            })?;
        let dict_tuple = match expected.and_then(|e| dict_entry_types(ctx, e).map(|(_, _, r)| r)) {
            Some(r) => r,
            None => {
                self.shapes
                    .positional_record(ctx, RecordKind::DictionaryEntry, [k_ty, v_ty])?
            }
        };
        let dict = self.emit_value(ArrayNewOp::new(ctx, dict_tuple.into(), vec![]), ctx);
        self.populate_from_entries(ctx, entries_val, dict)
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
        let inherited = self.boolean(ctx, true);
        Ok(self.intrinsic(
            ctx,
            Intrinsic::JsonHasProperty,
            vec![object, key, inherited],
        ))
    }

    /// `delete obj[key]` or `delete obj.prop` on a `Record<K, V>` dictionary or optional record field.
    pub(super) fn delete_operator(&mut self, ctx: &mut Context, inner: &'s Expr) -> Result<Value> {
        use hir_compat::MemberKey;
        let (object, property) = hir_compat::member(inner).ok_or_else(|| {
            unsupported!("delete operator requires a property or index access on a Record<K, V>")
        })?;
        let obj = self.defined_operand(ctx, object)?;
        let ty = obj.get_type(ctx);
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
