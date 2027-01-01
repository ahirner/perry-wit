//! String-keyed dictionaries.

use super::StorageField as Field;
use super::*;
use crate::lower::carriers::admitting;
use crate::lower::control_flow::Input;

impl<'s> FunctionBuilder<'s, '_> {
    fn matches_key(&mut self, entry: Value, key: Value) -> Result<Value> {
        let candidate = self.storage_field(entry, Field::Key)?;
        self.same_value(
            candidate,
            key,
            crate::lower::carriers::Equality::SameValueZero,
        )
    }

    fn lookup_key(&mut self, key: Value) -> Result<Value> {
        if key.get_type(self.ctx).deref(self.ctx).is::<JsonType>() {
            self.property_key(key)
        } else {
            self.display(key)
        }
    }

    fn lookup_entry(
        &mut self,
        collection: Value,
        key: Value,
        miss: impl FnOnce(&mut Self) -> Result<Value>,
        hit: impl FnOnce(&mut Self, Value) -> Result<Value>,
    ) -> Result<Value> {
        self.find_item(
            Input::Array(collection, crate::lower::control_flow::Holes::Skip),
            miss,
            |b, entry, _| b.matches_key(entry, key),
            |b, entry, _| hit(b, entry),
        )
    }

    pub(in crate::lower) fn kv_get(
        &mut self,
        coll: Value,
        key: Value,
        v_ty: TypeHandle,
    ) -> Result<Value> {
        let key = self.lookup_key(key)?;
        let opt_v_ty = admitting(self.ctx, v_ty, perry_mir::Absence::Undefined);
        self.lookup_entry(
            coll,
            key,
            |b| b.absent_literal(Absent::Undefined, Some(opt_v_ty)),
            |b, entry| {
                let value = b.storage_field(entry, Field::MapValue)?;
                b.fit(value, opt_v_ty)
            },
        )
    }

    pub(in crate::lower) fn kv_set(
        &mut self,
        coll: Value,
        key: Value,
        val: Value,
    ) -> Result<Value> {
        let (_, v_ty, record) = dict_entry_types(self.ctx, coll.get_type(self.ctx))
            .ok_or_else(|| internal!("expected dictionary storage"))?;
        let key = self.display(key)?;
        let val = self.fit(val, v_ty)?;
        self.lookup_entry(
            coll,
            key,
            |b| {
                let entry = b
                    .mir
                    .emit_value(AllocOp::new(b.ctx, record, vec![key, val]), b.ctx);
                b.mir
                    .emit_unchecked(ArrayPushOp::new(b.ctx, coll, entry), b.ctx);
                Ok(coll)
            },
            |b, entry| {
                b.set_storage_field(entry, Field::MapValue, val);
                Ok(coll)
            },
        )
    }

    pub(in crate::lower) fn kv_delete(&mut self, coll: Value, key: Value) -> Result<Value> {
        let key = self.lookup_key(key)?;
        self.retain_array(coll, |b, entry| {
            let matched = b.matches_key(entry, key)?;
            Ok(b.not(matched))
        })
    }
}
