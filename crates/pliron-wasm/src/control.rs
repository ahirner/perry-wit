//! Unstructured control flow with block arguments, structured into Wasm blocks by [crate::emit].
//!
//! Adapted from `pliron-llvm` (Apache-2.0, The pliron contributors).
use pliron::{
    builtin::op_interfaces::{IsTerminatorInterface, NResultsInterface},
    context::Context,
    derive::pliron_op,
    operation::Operation,
};

fn is_i32(ctx: &Context, value: pliron::value::Value) -> bool {
    use pliron::r#type::Typed;
    crate::types::val_type(ctx, value.get_type(ctx)) == Some(wasm_encoder::ValType::I32)
}

mod branches {
    pliron_control::control_flow_ops!(
        "wasm.br",
        "wasm.cond_br",
        "wasm.return",
        "wasm.br_table",
        super::is_i32,
        super::is_i32,
        "a signless i32"
    );
}
pub use branches::{BrOp, BrTableOp, CondBrOp, ReturnOp};

/// Trap unconditionally and mark control-flow paths that the emitter proves unreachable.
#[pliron_op(
    name = "wasm.unreachable",
    format = "",
    interfaces = [IsTerminatorInterface, NResultsInterface<0>, pliron::builtin::op_interfaces::NOpdsInterface<0>],
    verifier = "succ"
)]
pub struct UnreachableOp;

impl UnreachableOp {
    pub fn new(ctx: &mut Context) -> Self {
        Operation::new_op::<Self>(ctx, vec![], vec![], vec![], 0)
    }
}
