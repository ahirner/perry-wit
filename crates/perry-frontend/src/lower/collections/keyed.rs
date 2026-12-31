//! String-keyed dictionaries.

use super::StorageField as Field;
use super::*;
use crate::lower::carriers::admitting;
use crate::lower::control_flow::Input;

impl<'s> FunctionBuilder<'s, '_> {
    fn matches_key(&mut self, ctx: &mut Context, entry: Value, key: Value) -> Result<Value> {
        let candidate = self.storage_field(ctx, entry, Field::Key)?;
        self.same_value(
            ctx,
            candidate,
            key,
            crate::lower::carriers::Equality::SameValueZero,
        )
    }

    fn lookup_key(&mut self, ctx: &mut Context, key: Value) -> Result<Value> {
        if key.get_type(ctx).deref(ctx).is::<JsonType>() {
            self.property_key(ctx, key)
        } else {
            self.display(ctx, key)
        }
    }

    fn lookup_entry(
        &mut self,
        ctx: &mut Context,
        collection: Value,
        key: Value,
        miss: impl FnOnce(&mut Self, &mut Context) -> Result<Value>,
        hit: impl FnOnce(&mut Self, &mut Context, Value) -> Result<Value>,
    ) -> Result<Value> {
        self.find_item(
            ctx,
            Input::Array(collection, crate::lower::control_flow::Holes::Skip),
            miss,
            |b, ctx, entry, _| b.matches_key(ctx, entry, key),
            |b, ctx, entry, _| hit(b, ctx, entry),
        )
    }

    pub(in crate::lower) fn kv_get(
        &mut self,
        ctx: &mut Context,
        coll: Value,
        key: Value,
        v_ty: TypeHandle,
    ) -> Result<Value> {
        let key = self.lookup_key(ctx, key)?;
        let opt_v_ty = admitting(ctx, v_ty, perry_mir::Absence::Undefined);
        self.lookup_entry(
            ctx,
            coll,
            key,
            |b, ctx| b.absent_literal(ctx, Absent::Undefined, Some(opt_v_ty)),
            |b, ctx, entry| {
                let value = b.storage_field(ctx, entry, Field::MapValue)?;
                b.fit(ctx, value, opt_v_ty)
            },
        )
    }

    pub(in crate::lower) fn kv_set(
        &mut self,
        ctx: &mut Context,
        coll: Value,
        key: Value,
        val: Value,
    ) -> Result<Value> {
        let (_, v_ty, record) = dict_entry_types(ctx, coll.get_type(ctx))
            .ok_or_else(|| internal!("expected dictionary storage"))?;
        let key = self.display(ctx, key)?;
        let val = self.fit(ctx, val, v_ty)?;
        self.lookup_entry(
            ctx,
            coll,
            key,
            |b, ctx| {
                let entry = b
                    .mir
                    .emit_value(AllocOp::new(ctx, record, vec![key, val]), ctx);
                b.mir
                    .emit_unchecked(ArrayPushOp::new(ctx, coll, entry), ctx);
                Ok(coll)
            },
            |b, ctx, entry| {
                b.set_storage_field(ctx, entry, Field::MapValue, val);
                Ok(coll)
            },
        )
    }

    pub(in crate::lower) fn kv_delete(
        &mut self,
        ctx: &mut Context,
        coll: Value,
        key: Value,
    ) -> Result<Value> {
        let key = self.lookup_key(ctx, key)?;
        self.retain_array(ctx, coll, |b, ctx, entry| {
            let matched = b.matches_key(ctx, entry, key)?;
            Ok(b.not(ctx, matched))
        })
    }
}
