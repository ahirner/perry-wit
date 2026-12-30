// Upstream operators and unevaluated array elements.
use vstd::prelude::*;
verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp { Add, Sub, Mul, Div, Mod, Pow, BitAnd, BitOr, BitXor, Shl, Shr, UShr }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp { Neg, Not, BitNot, Pos }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UpdateOp { Increment, Decrement }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CompareOp { Eq, Ne, LooseEq, LooseNe, Lt, Le, Gt, Ge }
pub enum ArrayElement { Expr(usize), Hole, Spread(usize) }
}
