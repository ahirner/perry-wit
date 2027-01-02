//! `Record<K, V>` dictionaries and closed records: `Object.*`, `in`, `delete`.

use super::*;

impl<'s> FunctionBuilder<'s, '_> {
    /// Lower an object literal `{ k1: v1, ... }` when expected type is `Record<K, V>`.
    pub(crate) fn dict_literal(
        &mut self,
        fields: impl Iterator<Item = (&'s str, &'s Expr)>,
        v_ty: TypeHandle,
        tuple_rec: TypedHandle<RecordType>,
    ) -> Result<Value> {
        let dict = self.mir.emit_value(
            ArrayNewOp::new(self.ctx, tuple_rec.into(), vec![]),
            self.ctx,
        );
        for (name, val_expr) in fields {
            if self.static_type(val_expr)?.is_some() {
                self.discard_function_operand(val_expr)?;
                continue;
            }
            let k = self.mir.string(self.ctx, name);
            let v = self.coerced_operand(val_expr, v_ty)?;
            self.kv_set(dict, k, v)?;
        }
        Ok(dict)
    }

    /// Delete an array slot, dictionary entry, optional record field or dynamic property.
    pub(in crate::lower) fn delete_operator(
        &mut self,
        object: Value,
        property: hir_compat::MemberKey<'s>,
    ) -> Result<Value> {
        let key = match property {
            hir_compat::MemberKey::Computed(index, _) => self.expression(index)?,
            hir_compat::MemberKey::Named(name, _) => self.mir.string(self.ctx, name),
        };
        let obj = self.defined(object)?;
        let ty = obj.get_type(self.ctx);
        if dict_entry_types(self.ctx, ty).is_some() {
            self.kv_delete(obj, key)?;
            return Ok(self.mir.boolean(self.ctx, true));
        }
        let key = self.primitive_operand(key, "string")?;
        Ok(self.intrinsic(Intrinsic::JsonDelete, vec![obj, key]))
    }
}
