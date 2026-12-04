use super::*;
use perry_hir::ir::{BinaryOp, UnaryOp};

pub(crate) trait Evaluation<'h> {
    type Value;

    fn operand(&mut self, expr: &'h Expr) -> Result<Self::Value>;
    fn binary(
        &mut self,
        op: BinaryOp,
        left: Self::Value,
        right: Self::Value,
    ) -> Result<Self::Value>;
    fn unary(&mut self, op: UnaryOp, operand: Self::Value) -> Result<Self::Value>;
    fn logical_not(&mut self, expr: &'h Expr) -> Result<Self::Value>;

    fn arithmetic(&mut self, expr: &'h Expr) -> Result<Option<Self::Value>> {
        Ok(Some(match expr {
            Expr::Binary {
                op, left, right, ..
            } => {
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                self.binary(*op, left, right)?
            }
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => self.logical_not(operand)?,
            Expr::Unary { op, operand } => {
                let value = self.operand(operand)?;
                self.unary(*op, value)?
            }
            _ => return Ok(None),
        }))
    }
}

impl<'h> Evaluation<'h> for (&mut Solver<'h, '_>, &mut EvalState<'h>) {
    type Value = Ty;

    fn operand(&mut self, expr: &'h Expr) -> Result<Ty> {
        self.0.eval_expr(self.1, expr)
    }

    fn binary(&mut self, op: BinaryOp, left: Ty, right: Ty) -> Result<Ty> {
        Ok(builtins::binary_result(self.0.types, op, left, right))
    }

    fn unary(&mut self, op: UnaryOp, operand: Ty) -> Result<Ty> {
        Ok(builtins::unary_result(
            self.0.ctx,
            self.0.types,
            op,
            operand,
        ))
    }

    fn logical_not(&mut self, expr: &'h Expr) -> Result<Ty> {
        let value = self.operand(expr)?;
        self.unary(UnaryOp::Not, value)
    }
}
