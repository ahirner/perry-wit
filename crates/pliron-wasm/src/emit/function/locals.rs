//! Allocate locals in definition order using the last read at each emitted statement.
use super::{EmitResult, FunctionEmitter, schedule::is_constant};
use crate::types::val_type;
use pliron::{basic_block::BasicBlock, context::Ptr, r#type::Typed, value::Value};
use std::collections::HashMap;

impl FunctionEmitter<'_> {
    pub(super) fn assign_locals(&mut self, blocks: &[Ptr<BasicBlock>]) -> EmitResult<()> {
        let ctx = self.ctx;
        // Prefer reusing a branch argument's local for its parameter to avoid a move.
        let mut hints: HashMap<Value, Vec<Value>> = HashMap::new();
        for &block in blocks.iter().rev() {
            let terminator = block
                .deref(ctx)
                .get_terminator(ctx)
                .ok_or_else(|| self.malformed("missing terminator"))?;
            for (position, param) in pliron_control::forwarded_arguments(ctx, terminator) {
                let arg = terminator.deref(ctx).get_operand(position);
                hints.entry(param).or_default().push(arg);
                hints.entry(arg).or_default().push(param);
            }
        }

        let live = pliron_control::liveness::LiveValues::scheduled(ctx, blocks, |op| {
            self.folded.get(&op).copied()
        });
        live.assign(
            blocks,
            &mut self.locals,
            &mut self.local_types,
            &hints,
            |v| !v.defining_op().is_some_and(|op| is_constant(ctx, op)),
            |value| val_type(ctx, value.get_type(ctx)),
        )
        .ok_or_else(|| self.malformed("a value has a non-Wasm type"))?;
        // Group declarations by type while preserving parameter indices.
        let types = self.local_types.iter().copied();
        let mut declared: Vec<_> = types.zip(0..).skip(self.params).collect();
        declared.sort();
        self.local_types.truncate(self.params);
        self.local_types.extend(declared.iter().map(|&(ty, _)| ty));
        let renumbered: HashMap<u32, u32> = declared
            .into_iter()
            .map(|(_, old)| old)
            .zip(self.params as u32..)
            .collect();
        for local in self.locals.values_mut() {
            if let Some(&index) = renumbered.get(local) {
                *local = index;
            }
        }
        Ok(())
    }
}
