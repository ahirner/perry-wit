//! Physical storage used by the canonical ABI conversion traversal.
use super::*;
use crate::builder::Cursor;
use perry_wit_diagnostics::Diagnostic;

pub(super) enum Canonical<F> {
    Flat(F),
    Memory(Value, u32),
}

impl<F: std::ops::DerefMut> Canonical<F> {
    pub(super) fn at(&mut self, offset: u32) -> Canonical<&mut F::Target> {
        match self {
            Self::Flat(values) => Canonical::Flat(values),
            Self::Memory(address, base) => Canonical::Memory(*address, *base + offset),
        }
    }
}

impl Canonical<&mut &[Value]> {
    pub(super) fn read(
        &mut self,
        builder: &mut Cursor,
        ctx: &mut Context,
        kind: MemKind,
        offset: u32,
    ) -> Result<Value> {
        match self {
            Self::Flat(values) => values
                .split_off_first()
                .copied()
                .ok_or_else(|| Diagnostic::internal("too few flat values")),
            Self::Memory(address, base) => Ok(builder.load(ctx, kind, *address, *base + offset)),
        }
    }
}

impl<'a> Canonical<&mut &'a [Value]> {
    pub(super) fn sum_payload(self, ty: &AbiType) -> Result<Canonical<&'a [Value]>> {
        Ok(match self {
            Self::Memory(area, offset) => Canonical::Memory(area, offset),
            Self::Flat(values) => Canonical::Flat(
                values
                    .split_off(..ty.payload_slots()?.len())
                    .ok_or_else(|| internal!("too few joined flat values"))?,
            ),
        })
    }
}

impl<'a> Canonical<&'a [Value]> {
    pub(super) fn cursor(&mut self) -> Canonical<&mut &'a [Value]> {
        match self {
            Self::Flat(values) => Canonical::Flat(values),
            Self::Memory(area, offset) => Canonical::Memory(*area, *offset),
        }
    }

    pub(super) fn case<'s>(
        &self,
        b: &mut Cursor,
        ctx: &mut Context,
        field: &AbiField,
        slots: &'s mut Vec<Value>,
    ) -> Result<Canonical<&'s [Value]>> {
        Ok(match self {
            Self::Memory(area, offset) => Canonical::Memory(*area, offset + field.offset),
            Self::Flat(values) => {
                let layout = field.ty.direct()?;
                slots.clear();
                slots.extend_from_slice(
                    values
                        .get(..layout.len())
                        .ok_or_else(|| internal!("too few joined flat values"))?,
                );
                coerce_slots(b, ctx, slots, layout)?;
                Canonical::Flat(slots)
            }
        })
    }
}

impl Canonical<&mut Vec<Value>> {
    pub(super) fn write(
        &mut self,
        builder: &mut Cursor,
        ctx: &mut Context,
        kind: MemKind,
        offset: u32,
        value: Value,
    ) {
        match self {
            Self::Flat(values) => values.push(value),
            Self::Memory(address, base) => {
                builder.store(ctx, kind, *address, *base + offset, value)
            }
        }
    }
}

fn literal_bool(ctx: &Context, value: Value) -> Option<bool> {
    use pliron::{
        builtin::{attributes::IntegerAttr, ops::ConstantOp},
        operation::Operation,
        r#type::Typed,
    };
    if repr(ctx, value.get_type(ctx)).ok()? != Repr::Bool {
        return None;
    }
    let constant = Operation::get_op::<ConstantOp>(value.defining_op()?, ctx)?;
    let attr = constant.get_attr_builtin_constant_value(ctx)?;
    Some(!attr.downcast_ref::<IntegerAttr>()?.value().is_zero())
}

impl AbiType {
    pub(super) fn constant_memory(&self, ctx: &Context, value: Value) -> Option<Vec<u8>> {
        let mut bytes = vec![0; self.size as usize];
        self.write_literal(ctx, value, &mut bytes)?;
        Some(bytes)
    }

    fn write_literal(&self, ctx: &Context, value: Value, bytes: &mut [u8]) -> Option<()> {
        use pliron::{operation::Operation, r#type::Typed};
        let sum = match &self.kind {
            AbiKind::Scalar(Scalar::Bool) => {
                bytes[0] = literal_bool(ctx, value)?.into();
                return Some(());
            }
            AbiKind::Sum(sum) => sum,
            _ => return None,
        };
        let op = value.defining_op()?;
        let (tag, operand) = match sum {
            SumLayout::Option(_)
                if perry_mir::optional_value(ctx, value.get_type(ctx)).is_some() =>
            {
                if perry_mir::is_any::<(perry_mir::NullOp, perry_mir::UndefOp)>(ctx, op) {
                    ("none", None)
                } else if Operation::is_op::<perry_mir::WrapOp>(op, ctx) {
                    ("some", Some(op.deref(ctx).get_operand(0)))
                } else {
                    return None;
                }
            }
            // A second use can publish or mutate the record before the boundary reads it.
            SumLayout::Result(_)
                if value.num_uses(ctx) == 1 && Operation::is_op::<perry_mir::AllocOp>(op, ctx) =>
            {
                let record = perry_mir::typed::<RecordType>(ctx, value.get_type(ctx))?;
                let record = record.deref(ctx);
                let field = |key| record.field(key).map(|(i, _)| op.deref(ctx).get_operand(i));
                let ok = literal_bool(ctx, field(perry_mir::RESULT_TAG)?)?;
                (
                    if ok { "ok" } else { "err" },
                    field(perry_mir::RESULT_PAYLOADS[usize::from(!ok)]),
                )
            }
            _ => return None,
        };
        let (case, (_, field)) = sum.named_case(tag)?;
        let width = sum.discriminant().ok()?.bytes() as usize;
        bytes[..width].copy_from_slice(&(case as u32).to_le_bytes()[..width]);
        if let Some(field) = field {
            field
                .ty
                .write_literal(ctx, operand?, &mut bytes[field.offset as usize..])?;
        }
        Some(())
    }
}

pub(super) fn coerce_slots(
    b: &mut Cursor,
    ctx: &mut Context,
    values: &mut [Value],
    to: &[WasmType],
) -> Result<()> {
    ensure_internal!(values.len() <= to.len(), "invalid joined payload layout");
    for (value, &ty) in values.iter_mut().zip(to) {
        *value = b.repack_bits(ctx, *value, flat_type(ctx, ty));
    }
    Ok(())
}
