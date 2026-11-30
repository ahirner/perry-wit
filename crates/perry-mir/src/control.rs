//! Unstructured control flow with block arguments.
//!
//! Adapted from `pliron-llvm` (Apache-2.0, The pliron contributors).
pliron_control::control_flow_ops!(
    "perry.br",
    "perry.cond_br",
    "perry.return",
    "perry.br_table",
    |ctx, value: pliron::value::Value| {
        use pliron::r#type::Typed;
        value
            .get_type(ctx)
            .deref(ctx)
            .is::<pliron::builtin::types::FP64Type>()
    },
    crate::scalar::is_bool,
    "a signless i1"
);
