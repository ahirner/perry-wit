//! Lower Math and bitwise intrinsics.
use crate::function::FunctionLowering;
use perry_abi::layout::numeric::Integer;
use perry_mir::{CompareKind, Intrinsic};
use perry_wit_diagnostics::Result;
use pliron::{
    context::{Context, Ptr},
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_wasm::attrs::NumOpcode;

impl FunctionLowering<'_, '_> {
    pub(crate) fn bitwise_intrinsic(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        intrinsic: Intrinsic,
    ) -> Result<Option<Value>> {
        let opcode = match intrinsic {
            Intrinsic::MathImul => NumOpcode::I32Mul,
            Intrinsic::BitAnd => NumOpcode::I32And,
            Intrinsic::BitOr => NumOpcode::I32Or,
            Intrinsic::BitXor | Intrinsic::BitNot => NumOpcode::I32Xor,
            Intrinsic::ShiftLeft => NumOpcode::I32Shl,
            Intrinsic::ShiftRight => NumOpcode::I32ShrS,
            Intrinsic::ShiftRightUnsigned => NumOpcode::I32ShrU,
            _ => return Ok(None),
        };
        let domain = if intrinsic == Intrinsic::ShiftRightUnsigned {
            Integer::U32
        } else {
            Integer::I32
        };
        let integer_ty: TypeHandle = perry_mir::integer_type(ctx, domain).into();
        let mut args = Vec::with_capacity(2);
        let count = op.deref(ctx).get_num_operands();
        for index in 0..count {
            args.push(self.cast_operand(ctx, op, index, integer_ty)?);
        }
        if intrinsic == Intrinsic::BitNot {
            args.push(self.i32_const(ctx, -1));
        }
        // Wasm shifts mask their count to five bits, as JavaScript requires.
        let bits = self.num(ctx, opcode, args);
        let result_ty = op.deref(ctx).get_result(0).get_type(ctx);
        Ok(Some(self.numeric_cast(ctx, bits, integer_ty, result_ty)?))
    }

    pub(crate) fn numeric_intrinsic(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        intrinsic: Intrinsic,
    ) -> Result<Option<Value>> {
        let opcode = match intrinsic {
            Intrinsic::MathFloor => Some(NumOpcode::F64Floor),
            Intrinsic::MathCeil => Some(NumOpcode::F64Ceil),
            Intrinsic::MathTrunc => Some(NumOpcode::F64Trunc),
            Intrinsic::MathAbs => Some(NumOpcode::F64Abs),
            Intrinsic::MathMin => Some(NumOpcode::F64Min),
            Intrinsic::MathMax => Some(NumOpcode::F64Max),
            Intrinsic::MathRound => None,
            _ => return Ok(None),
        };
        let ty = op.deref(ctx).get_result(0).get_type(ctx);
        let lhs = op.deref(ctx).get_operand(0);
        let value = self.mapped(ctx, lhs)?;
        let extremum = matches!(intrinsic, Intrinsic::MathMin | Intrinsic::MathMax);
        if let Some(domain) = perry_mir::integer_domain(ctx, ty) {
            return Ok(Some(
                if intrinsic == Intrinsic::MathAbs && domain.signed() {
                    let zero = self.zero(ctx, value.get_type(ctx));
                    let negative = self.scalar_comparison(ctx, CompareKind::Lt, ty, value, zero)?;
                    let magnitude = self.apply_integer_sign(ctx, value, negative);
                    self.normalize_integer(ctx, magnitude, domain)
                } else if extremum {
                    let rhs = self.operand(ctx, op, 1)?;
                    let less = self.scalar_comparison(ctx, CompareKind::Lt, ty, value, rhs)?;
                    let (a, b) = if intrinsic == Intrinsic::MathMin {
                        (value, rhs)
                    } else {
                        (rhs, value)
                    };
                    self.select(ctx, less, a, b)
                } else {
                    value
                },
            ));
        }
        Ok(Some(match opcode {
            Some(opcode) => {
                let operands = if extremum {
                    vec![value, self.operand(ctx, op, 1)?]
                } else {
                    vec![value]
                };
                self.num(ctx, opcode, operands)
            }
            None => self.round_half_up(ctx, value),
        }))
    }

    /// ECMAScript rounds halves toward positive infinity while preserving the sign of zero.
    fn round_half_up(&mut self, ctx: &mut Context, value: Value) -> Value {
        let floor = self.num(ctx, NumOpcode::F64Floor, vec![value]);
        let fraction = self.num(ctx, NumOpcode::F64Sub, vec![value, floor]);
        let half = self.f64_const(ctx, 0.5);
        let up = self.num(ctx, NumOpcode::F64Ge, vec![fraction, half]);
        let one = self.f64_const(ctx, 1.0);
        let next = self.num(ctx, NumOpcode::F64Add, vec![floor, one]);
        let rounded = self.select(ctx, up, next, floor);
        self.num(ctx, NumOpcode::F64Copysign, vec![rounded, value])
    }
}
