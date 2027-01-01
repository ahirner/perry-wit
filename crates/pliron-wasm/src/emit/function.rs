//! Per-function emission state: the CFG analyses the structuring needs (reverse postorder,
//! dominator tree, loop headers, merge nodes), and assembling the finished body.
mod locals;
mod peephole;
mod schedule;
mod structure;
mod values;

use super::{EmitError, EmitResult};
use crate::{control::BrTableOp, types::ValType};
use peephole::peephole;
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{OneRegionInterface, SymbolOpInterface},
        ops::FuncOp,
    },
    common_traits::Named,
    context::{Context, Ptr},
    graph::{
        dominance::{DomTree, compute_dominator_tree},
        traversals::region::DFSTraversal,
    },
    identifier::Identifier,
    operation::Operation,
    region::Region,
    value::Value,
};
use std::collections::{HashMap, HashSet};
use wasm_encoder::{Function, Instruction, NameMap};

/// Enclosing constructs of the code being emitted, ordered innermost last so a branch target's
/// label index equals its distance from the end.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Frame {
    IfThenElse,
    LoopHeadedBy(Ptr<BasicBlock>),
    BlockFollowedBy(Ptr<BasicBlock>),
}

/// A function's code-section body and its local names.
pub(super) struct Emitted {
    pub(super) body: Function,
    pub(super) names: NameMap,
}

/// Emits one `builtin.func`. [FunctionEmitter::new] analyses the CFG, schedules values onto
/// the stack, and allocates locals, and [FunctionEmitter::emit] structures and encodes the body.
pub(super) struct FunctionEmitter<'a> {
    ctx: &'a Context,
    name: String,
    function_index: &'a HashMap<Identifier, u32>,
    results: Vec<ValType>,
    entry: Ptr<BasicBlock>,
    dom: DomTree<Ptr<Region>, Context>,
    loop_headers: HashSet<Ptr<BasicBlock>>,
    /// Reverse-postorder position of every merge node.
    merge_nodes: HashMap<Ptr<BasicBlock>, usize>,
    /// Single-use definitions evaluated in place at their user.
    folded: HashMap<Ptr<Operation>, Ptr<Operation>>,
    locals: HashMap<Value, u32>,
    local_types: Vec<ValType>,
    params: usize,
    frames: Vec<Frame>,
    code: Vec<Instruction<'static>>,
}

impl<'a> FunctionEmitter<'a> {
    pub(super) fn new(
        ctx: &'a Context,
        function: &FuncOp,
        function_index: &'a HashMap<Identifier, u32>,
        params: Vec<ValType>,
        results: Vec<ValType>,
    ) -> EmitResult<Self> {
        let name = function.get_symbol_name(ctx).to_string();
        let region = function.get_region(ctx);
        let entry = function.get_entry_block(ctx);

        let mut blocks: Vec<_> = DFSTraversal::new(ctx, &region).post_order().collect();
        blocks.reverse();
        let dom = compute_dominator_tree(ctx, &region);

        let mut loop_headers = HashSet::new();
        let mut forward_preds: HashMap<Ptr<BasicBlock>, usize> = HashMap::new();
        // A `br_table` reaches its targets by label, so its forward targets are merge nodes
        // even with a single predecessor.
        let mut table_targets = HashSet::new();
        let mut merge_nodes = HashMap::new();
        let mut visited = HashSet::new();
        for (position, &block) in blocks.iter().enumerate() {
            visited.insert(block);
            // Every forward edge into `block` leaves a block visited before it.
            if table_targets.contains(&block)
                || forward_preds.get(&block).is_some_and(|&count| count > 1)
            {
                merge_nodes.insert(block, position);
            }
            let is_table = block
                .deref(ctx)
                .get_terminator(ctx)
                .is_some_and(|t| Operation::get_op::<BrTableOp>(t, ctx).is_some());
            for succ in block.deref(ctx).succs(ctx) {
                if !visited.contains(&succ) {
                    *forward_preds.entry(succ).or_default() += 1;
                    if is_table {
                        table_targets.insert(succ);
                    }
                } else if dom.dominates(&succ, &block) {
                    loop_headers.insert(succ);
                } else {
                    return Err(EmitError::Irreducible {
                        function: name,
                        block: succ.deref(ctx).unique_name(ctx).to_string(),
                    });
                }
            }
        }

        let mut emitter = FunctionEmitter {
            ctx,
            name,
            function_index,
            results,
            entry,
            dom,
            loop_headers,
            merge_nodes,
            folded: HashMap::new(),
            locals: entry
                .deref(ctx)
                .arguments()
                .enumerate()
                .map(|(index, arg)| (arg, index as u32))
                .collect(),
            params: params.len(),
            local_types: params,
            frames: Vec::new(),
            code: Vec::new(),
        };
        for &block in &blocks {
            emitter.schedule(block);
        }
        emitter.assign_locals(&blocks)?;
        Ok(emitter)
    }

    fn malformed(&self, message: impl Into<String>) -> EmitError {
        EmitError::Malformed {
            function: self.name.clone(),
            message: message.into(),
        }
    }

    /// The error for an op outside the wasm dialect.
    fn unsupported(&self, op: Ptr<Operation>) -> EmitError {
        EmitError::UnsupportedOp {
            function: self.name.clone(),
            op: Operation::get_op_dyn(op, self.ctx).get_opid().to_string(),
        }
    }

    /// Structure and encode the function body.
    pub(super) fn emit(mut self) -> EmitResult<Emitted> {
        self.do_tree(self.entry)?;
        let falls_off = !matches!(
            self.code.last(),
            Some(
                Instruction::Return
                    | Instruction::Unreachable
                    | Instruction::Br(_)
                    | Instruction::BrTable(..)
            )
        );
        if falls_off && !self.results.is_empty() {
            self.code.push(Instruction::Unreachable);
        }
        if matches!(self.code.last(), Some(Instruction::Return)) {
            self.code.pop();
        }
        self.code.push(Instruction::End);

        let declared = self.local_types.iter().skip(self.params);
        let mut body = Function::new_with_locals_types(declared.map(|&ty| ty.into()));
        for instruction in &peephole(self.code) {
            body.instruction(instruction);
        }
        let mut names = NameMap::new();
        let mut named: Vec<_> = self
            .locals
            .iter()
            .map(|(value, index)| (*index, value.unique_name(self.ctx).to_string()))
            .collect();
        named.sort();
        named.dedup_by_key(|(index, _)| *index);
        for (index, name) in named {
            names.append(index, &name);
        }
        Ok(Emitted { body, names })
    }
}
