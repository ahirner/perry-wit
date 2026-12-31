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
        let dict = self
            .mir
            .emit_value(ArrayNewOp::new(ctx, tuple_rec.into(), vec![]), ctx);
        for &(name, val_expr) in fields {
            if self.erased_operand(val_expr)? {
                self.discard_function_operand(ctx, val_expr)?;
                continue;
            }
            let k = self.mir.string(ctx, name);
            let v = self.coerced_operand(ctx, val_expr, v_ty)?;
            self.kv_set(ctx, dict, k, v)?;
        }
        Ok(dict)
    }

    /// Delete an array slot, dictionary entry, optional record field or dynamic property.
    pub(in crate::lower) fn delete_operator(
        &mut self,
        ctx: &mut Context,
        object: Value,
        property: hir_compat::MemberKey<'s>,
    ) -> Result<Value> {
        let key = match property {
            hir_compat::MemberKey::Computed(index, _) => self.expression(ctx, index)?,
            hir_compat::MemberKey::Named(name, _) => self.mir.string(ctx, name),
        };
        let obj = self.defined(ctx, object)?;
        let ty = obj.get_type(ctx);
        if dict_entry_types(ctx, ty).is_some() {
            self.kv_delete(ctx, obj, key)?;
            return Ok(self.mir.boolean(ctx, true));
        }
        let key = self.primitive_operand(ctx, key, "string")?;
        Ok(self.intrinsic(ctx, Intrinsic::JsonDelete, vec![obj, key]))
    }
}
