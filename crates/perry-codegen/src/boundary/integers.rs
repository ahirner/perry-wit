//! Pliron instructions for the canonical integer boundary.
use super::*;
use crate::builder::Cursor;
use perry_abi::layout::bigint;

pub(super) struct Writer<'a>(pub(super) &'a mut Cursor, pub(super) &'a mut Context);

impl wide::Emit for Writer<'_> {
    type V = Value;
    type Result = Value;

    fn load(&mut self, v: Value) -> (Value, Value, Value) {
        let Self(c, ctx) = self;
        (
            c.load(ctx, MemKind::I64, v, bigint::MAGNITUDE),
            c.load(ctx, MemKind::I32, v, bigint::NEGATIVE),
            c.load(ctx, MemKind::I32, v, bigint::EXTRA_LEN),
        )
    }

    fn select(&mut self, test: Value, yes: u64, no: u64) -> Value {
        let Self(c, ctx) = self;
        let a = c.i64_const(ctx, yes);
        let b = c.i64_const(ctx, no);
        c.select(ctx, test, a, b)
    }

    fn greater(&mut self, x: Value, y: Value) -> Value {
        self.0.num(self.1, NumOpcode::I64GtU, vec![x, y])
    }

    fn high(&mut self, x: Value) -> Value {
        let zero = self.0.i64_const(self.1, 0);
        self.0.num(self.1, NumOpcode::I64LtS, vec![x, zero])
    }

    fn either(&mut self, x: Value, y: Value) -> Value {
        self.0.num(self.1, NumOpcode::I32Or, vec![x, y])
    }

    fn sign(&mut self, x: Value, neg: Value) -> Value {
        crate::numeric::apply_integer_sign(self.0, self.1, x, neg)
    }

    fn write(self, x: Value, invalid: Option<Value>) -> Value {
        if let Some(flag) = invalid {
            trap_if(self.0, self.1, flag);
        }
        x
    }
}

/// Continue only when `condition` is false; otherwise trap.
pub(super) fn trap_if(cursor: &mut Cursor, ctx: &mut Context, condition: Value) {
    let valid = cursor.enter_if(ctx, condition);
    cursor.trap(ctx);
    cursor.block = valid;
}
