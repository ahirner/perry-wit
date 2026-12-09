//! Dense-array methods lowered inline: callbacks of `map`/`filter`.
use super::*;
use crate::collections::Yield::{Item, Pair};
use crate::lower::control_flow::{ArrayOutput, Holes, Input, Span};
use perry_mir::ArrayAtOp;

mod callback;
mod index;
mod loops;
mod transform;
#[derive(Clone, Copy)]
pub(super) enum Direction {
    Forward,
    Reverse,
}
impl Direction {
    pub(super) fn index(
        self,
        b: &mut FunctionBuilder,
        ctx: &mut Context,
        len: Value,
        step: Value,
    ) -> Value {
        match self {
            Self::Forward => step,
            Self::Reverse => {
                let one = b.number(ctx, 1.0);
                let last = b.binary(ctx, BinaryKind::Sub, len, one);
                b.binary(ctx, BinaryKind::Sub, last, step)
            }
        }
    }
}
#[derive(Clone, Copy)]
pub(super) enum Transform {
    Map,
    Filter,
    FlatMap,
}
#[derive(Clone, Copy)]
pub(super) enum Mutation {
    InPlace,
    Copy,
}
