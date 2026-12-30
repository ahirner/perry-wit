use super::{
    registers::Registers,
    scalar::Code,
    value::{absent, put},
};
use crate::engine::solve::member::{Edit, Port, Reference};
use crate::engine::{
    relation::Slot,
    solve::{body::Effect, issue::Instructions, member::Key, property::Property},
    types::{ObjectProp, TypeTable},
};
use perry_mir::{self as mir, Intrinsic as I, PlironResultExt};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{context::Context, op::Op, r#type::TypeHandle, value::Value};

pub(super) struct Literal<'a> {
    pub(super) object: Slot,
    pub(super) storage: TypeHandle,
    pub(super) keys: &'a [ObjectProp],
    pub(super) types: &'a TypeTable,
}

impl Literal<'_> {
    pub(super) fn allocate(
        self,
        code: Code<'_>,
        ctx: &mut Context,
        regs: &Registers,
        steps: &mut Instructions<'_>,
    ) -> Result<Value> {
        let mut read = |ctx: &mut Context, key: &ObjectProp| {
            let mismatch =
                || Diagnostic::internal("record initializer lost its receiver, field or value");
            let Some((_, Effect::Access(m))) = steps.next(ctx) else {
                return Err(mismatch());
            };
            let Reference {
                receiver: at,
                key: Key::Fixed(Property::Field(name)),
                edit: Edit::Data(Port::Write(v)),
                ..
            } = m.command.value
            else {
                return Err(mismatch());
            };
            if at != self.object
                || key.name != name
                || v.0.0 != at.0.0
                || m.command.storage != self.storage
            {
                return Err(mismatch());
            }
            regs.read(code.block, ctx, v.0.1)
        };
        if self.storage == code.types.dynamic {
            let obj = code.service(ctx, I::JsonObject, vec![]);
            for key in self.keys {
                let x = read(ctx, key)?;
                let k = code.text(ctx, self.types.name_str(key.name));
                let args = vec![obj, code.json(ctx, k), code.json(ctx, x)];
                mir::IntrinsicOp::new(ctx, I::JsonSet, args)
                    .get_operation()
                    .insert_at_back(code.block, ctx);
            }
            return Ok(obj);
        }
        let ty = mir::typed::<mir::RecordType>(ctx, self.storage).ok_or_else(|| {
            Diagnostic::internal(format!(
                "expected record storage, got {:?}",
                self.storage.deref(ctx)
            ))
        })?;
        let n = ty.deref(ctx).fields().to_diag(ctx)?.len();
        let mut values = Vec::with_capacity(n);
        let mut order = Vec::new();
        let mut indirect = None;
        for (i, key) in self.keys.iter().enumerate() {
            let name = self.types.name_str(key.name);
            let x = read(ctx, key)?;
            let direct = ty
                .deref(ctx)
                .fields()
                .to_diag(ctx)?
                .get(i)
                .filter(|(k, _)| name == k)
                .map(|p| p.1);
            if indirect.is_none()
                && let Some(t) = direct
            {
                values.push(code.adapt(ctx, x, t)?);
                continue;
            }
            let slots = indirect.get_or_insert_with(|| {
                order.extend(0..i as u32);
                let mut slots = vec![None; n];
                for (s, v) in slots.iter_mut().zip(values.drain(..)) {
                    *s = Some(v);
                }
                slots
            });
            let (j, t) = ty
                .deref(ctx)
                .field(name)
                .ok_or_else(|| Diagnostic::internal(format!("missing record field {name}")))?;
            if slots[j].replace(code.adapt(ctx, x, t)?).is_none() {
                order.push(j as u32);
            }
        }
        if let Some(slots) = indirect {
            for (j, v) in slots.into_iter().enumerate() {
                values.push(match v {
                    Some(x) => x,
                    None => omitted(code, ctx, self.storage, j)?,
                });
            }
        } else if values.len() != n {
            order.extend(0..values.len() as u32);
            for j in values.len()..n {
                values.push(omitted(code, ctx, self.storage, j)?);
            }
        } else {
            return Ok(put(code.block, mir::AllocOp::new(ctx, ty, values), ctx));
        }
        Ok(put(
            code.block,
            mir::AllocOp::ordered(ctx, ty, values, order),
            ctx,
        ))
    }
}
fn omitted(code: Code<'_>, ctx: &mut Context, storage: TypeHandle, j: usize) -> Result<Value> {
    let ty = mir::typed::<mir::RecordType>(ctx, storage).expect("record");
    let t = ty.deref(ctx).fields().to_diag(ctx)?[j].1;
    Ok(absent(code.block, ctx, mir::Absent::Omitted, t))
}
