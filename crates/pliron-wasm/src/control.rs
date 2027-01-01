//! Unstructured control flow with block arguments, structured into Wasm blocks by [crate::emit].
//!
//! Adapted from `pliron-llvm` (Apache-2.0, The pliron contributors).
use pliron::{
    builtin::op_interfaces::IsTerminatorInterface, common_traits::Verify, context::Context, op::Op,
    operation::Operation, result::Result,
};
use pliron_control::op_schema;

mod branches {
    pliron_control::control_flow_ops!(
        "wasm.br",
        "wasm.cond_br",
        "wasm.return",
        "wasm.br_table",
        crate::types::is_i32,
        crate::types::is_i32,
        "a signless i32"
    );
}
pub use branches::{BrOp, BrTableOp, CondBrOp, ReturnOp};

op_schema! {
    /// Trap unconditionally and mark control-flow paths that the emitter proves unreachable.
    pub UnreachableOp() -> infallible;
    name = "wasm.unreachable";
    format = "";
    interfaces = [IsTerminatorInterface];
    result(ctx): () = ();
}
