//! Optional values: the `undefined` and `null` sentinels of each representation, absence
//! tests and the optional ops.
use crate::{function::FunctionLowering, repr::repr};
use perry_abi::layout::descriptor::{Absent, Sentinel};
use perry_mir::{
    Absence, AggregateViewOp, ErrorKind, IsAbsentOp, OptionalCastOp, ToNumberOp, ToStringOp,
    UnwrapOp, WrapOp, absence, stored_absence,
};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_wasm::attrs::NumOpcode;

fn sentinel(ctx: &Context, ty: TypeHandle, kind: Absent) -> Result<Sentinel> {
    kind.bits(repr(ctx, ty)?)
        .ok_or_else(|| Diagnostic::internal("optional fixed-width integer has no representation"))
}

impl FunctionLowering<'_, '_> {
    /// Lower an optional-value operation, returning `false` for other operations.
    pub(crate) fn optional_op(&mut self, ctx: &mut Context, op: Ptr<Operation>) -> Result<bool> {
        if let Some(kind) = stored_absence(ctx, op) {
            let ty = op.deref(ctx).get_result(0).get_type(ctx);
            let value = self.absent_value(ctx, ty, kind)?;
            self.define(ctx, op, value);
            return Ok(true);
        }
        if perry_mir::is_any::<(WrapOp, AggregateViewOp, OptionalCastOp, UnwrapOp)>(ctx, op) {
            let mir = op.deref(ctx).get_operand(0);
            let value = self.mapped(ctx, mir)?;
            if Operation::is_op::<OptionalCastOp>(op, ctx) {
                let target = op.deref(ctx).get_result(0).get_type(ctx);
                self.check_optional_cast(ctx, value, mir.get_type(ctx), target)?;
            } else if Operation::is_op::<UnwrapOp>(op, ctx) && perry_mir::may_throw(ctx, op) {
                let absent = self.absence_test(ctx, value, mir.get_type(ctx), Absence::Both)?;
                self.throw_if(ctx, absent, ErrorKind::TypeError);
            }
            self.define(ctx, op, value);
            return Ok(true);
        }
        if let Some(test) = Operation::get_op::<IsAbsentOp>(op, ctx) {
            let mir = op.deref(ctx).get_operand(0);
            let value = self.mapped(ctx, mir)?;
            let result = self.absence_test(ctx, value, mir.get_type(ctx), test.states(ctx))?;
            self.define(ctx, op, result);
            return Ok(true);
        }
        let text = Operation::is_op::<ToStringOp>(op, ctx);
        if text || Operation::is_op::<ToNumberOp>(op, ctx) {
            let mir = op.deref(ctx).get_operand(0);
            let value = self.mapped(ctx, mir)?;
            let ty = mir.get_type(ctx);
            let mut result = value;
            if let Some(states) = absence(ctx, ty) {
                for &marker in states.sentinels() {
                    let matched = self.is_sentinel(ctx, value, ty, marker)?;
                    let converted = if text {
                        let address = self.state.data.string(marker.text());
                        self.i32_const(ctx, address as i32)
                    } else {
                        self.f64_const(ctx, marker.number())
                    };
                    result = self.select(ctx, matched, converted, result);
                }
            }
            self.define(ctx, op, result);
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn read_slot(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        value: Value,
    ) -> Result<Value> {
        if !perry_mir::admits_undefined(ctx, ty) {
            return Ok(value);
        }
        let omitted = self.is_sentinel(ctx, value, ty, Absent::Omitted)?;
        let undefined = self.absent_value(ctx, ty, Absent::Undefined)?;
        Ok(self.select(ctx, omitted, undefined, value))
    }

    pub(super) fn absent_value(
        &mut self,
        ctx: &mut Context,
        ty: TypeHandle,
        kind: Absent,
    ) -> Result<Value> {
        Ok(match sentinel(ctx, ty, kind)? {
            Sentinel::FloatBits(bits) => {
                let bits = self.i64_const(ctx, bits);
                self.num(ctx, NumOpcode::F64ReinterpretI64, vec![bits])
            }
            Sentinel::Word(word) => self.i32_const(ctx, word),
        })
    }

    /// Omitted properties compare as undefined.
    pub(crate) fn absence_test(
        &mut self,
        ctx: &mut Context,
        value: Value,
        ty: TypeHandle,
        states: Absence,
    ) -> Result<Value> {
        let Some(test) = absence(ctx, ty).and_then(|a| a.refine(states, true)) else {
            return Ok(self.i32_const(ctx, 0));
        };
        let (&first, rest) = test
            .sentinels()
            .split_first()
            .expect("nonempty absence states");
        let mut matched = self.is_sentinel(ctx, value, ty, first)?;
        for &marker in rest {
            let other = self.is_sentinel(ctx, value, ty, marker)?;
            matched = self.num(ctx, NumOpcode::I32Or, vec![matched, other]);
        }
        Ok(matched)
    }

    /// Throw a `TypeError` when `value` holds an absence `source` admits but `target` does
    /// not. Both types share a representation, so the value itself is reused unchanged.
    pub(crate) fn check_optional_cast(
        &mut self,
        ctx: &mut Context,
        value: Value,
        source: TypeHandle,
        target: TypeHandle,
    ) -> Result<()> {
        let from = absence(ctx, source)
            .ok_or_else(|| Diagnostic::internal("optional cast from a non-optional type"))?;
        let to = absence(ctx, target)
            .ok_or_else(|| Diagnostic::internal("optional cast to a non-optional type"))?;
        if let Some(rejected) = from.refine(to, false) {
            let test = self.absence_test(ctx, value, source, rejected)?;
            self.throw_if(ctx, test, ErrorKind::TypeError);
        }
        Ok(())
    }

    pub(crate) fn undefined(&mut self, ctx: &mut Context, ty: TypeHandle) -> Result<Value> {
        self.absent_value(ctx, ty, Absent::Undefined)
    }

    pub(super) fn is_sentinel(
        &mut self,
        ctx: &mut Context,
        value: Value,
        ty: TypeHandle,
        kind: Absent,
    ) -> Result<Value> {
        Ok(match sentinel(ctx, ty, kind)? {
            Sentinel::FloatBits(bits) => {
                let value = self.num(ctx, NumOpcode::I64ReinterpretF64, vec![value]);
                let sentinel = self.i64_const(ctx, bits);
                self.num(ctx, NumOpcode::I64Eq, vec![value, sentinel])
            }
            Sentinel::Word(word) => {
                let sentinel = self.i32_const(ctx, word);
                self.num(ctx, NumOpcode::I32Eq, vec![value, sentinel])
            }
        })
    }
}
