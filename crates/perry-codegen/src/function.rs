//! The lowering of one function: its builder state, the mapping of MIR blocks and values,
//! and the translation of its ops in reverse post-order.
use crate::{
    async_split,
    module::ModuleState,
    repr::i32_type,
    root_frame::RootFrame,
    values::{self, Carriers},
};
use perry_mir::{CaughtOp, PlironResultExt as _};
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{OneRegionInterface, SingleBlockRegionInterface, SymbolOpInterface},
        ops::FuncOp,
        types::FunctionType,
    },
    context::{Context, Ptr},
    linked_list::{ContainsLinkedList, LinkedList},
    operation::Operation,
    region::Region,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use std::collections::HashMap;

/// Rollback state for one canonical boundary lowering transaction (resources, root mark,
/// and newly lowered outbound stream/future handles).
#[derive(Clone, Copy, Default)]
pub(crate) struct BoundaryRollback {
    pub(crate) scope: Option<Value>,
    pub(crate) moved_owner: Option<Value>,
    pub(crate) roots: Option<Value>,
    pub(crate) stream_mark: Option<Value>,
    pub(crate) future_mark: Option<Value>,
}

/// Builds the Wasm body of one function (or of generated glue) into the module state.
/// Lowering methods are organized across the topical modules, and instruction builders live in `builder`.
pub(crate) struct FunctionLowering<'s, 'e> {
    pub(crate) state: &'s mut ModuleState<'e>,
    pub(crate) region: Ptr<Region>,
    /// The entry block, where values that must dominate every use are computed.
    pub(crate) entry: Ptr<BasicBlock>,
    /// The block new ops are appended to.
    pub(crate) block: Ptr<BasicBlock>,
    /// Wasm value of each MIR value defined so far.
    pub(crate) values: HashMap<Value, Carriers<Value>>,
    /// Wasm block of each MIR block.
    pub(crate) blocks: HashMap<Ptr<BasicBlock>, Ptr<BasicBlock>>,
    /// Whether the function returns an exception status after its results.
    pub(crate) throws: bool,
    pub(crate) atomic_construction: bool,
    /// Wasm result types, without the status.
    pub(crate) results: Vec<TypeHandle>,
    pub(crate) throw_block: Option<Ptr<BasicBlock>>,
    /// Active landing block and result types while lowering an op followed by `perry.caught`.
    /// The block takes the status followed by the op's results (zero on the exceptional edge),
    /// so the results dominate the code after it.
    pub(crate) landing: Option<(Ptr<BasicBlock>, Vec<TypeHandle>)>,
    /// The frame, when lowering the step function of an async function.
    pub(crate) frame: Option<&'s mut async_split::Frame>,
    /// The runtime's table of one-character ASCII strings, once loaded.
    pub(crate) ascii_strings: Option<Value>,
    /// The activation's root frame, or the root stack top at entry; restored on every exit.
    pub(crate) root_base: Option<Value>,
    /// Root slots of references live at safe points.
    pub(crate) root_frame: RootFrame,
    /// The root stack descriptor, once loaded.
    pub(crate) root_stack: Option<Value>,
    /// Bounded activation storage of the frame-tier records, if any.
    pub(crate) local_frame: Option<Value>,
    pub(crate) record_slots: HashMap<Ptr<Operation>, crate::memory::RecordStorage>,
    /// While lowering canonical arguments: allocations are roots until the call returns.
    pub(crate) canonical_borrows: bool,
    /// Rollback state for the active canonical lowering transaction.
    pub(crate) boundary_tx: BoundaryRollback,
}

impl<'s, 'e> FunctionLowering<'s, 'e> {
    /// Start emitting a Wasm function at its entry block.
    pub(crate) fn glue(state: &'s mut ModuleState<'e>, ctx: &Context, function: &FuncOp) -> Self {
        let entry = function.get_entry_block(ctx);
        FunctionLowering {
            state,
            region: function.get_region(ctx),
            entry,
            block: entry,
            values: HashMap::new(),
            blocks: HashMap::new(),
            throws: false,
            atomic_construction: false,
            results: vec![],
            throw_block: None,
            landing: None,
            frame: None,
            ascii_strings: None,
            root_base: None,
            root_frame: RootFrame::default(),
            root_stack: None,
            local_frame: None,
            record_slots: HashMap::new(),
            canonical_borrows: false,
            boundary_tx: BoundaryRollback::default(),
        }
    }

    pub(crate) fn parameters(&self, ctx: &Context) -> Vec<Value> {
        self.entry.deref(ctx).arguments().collect()
    }

    pub(crate) fn attach(self, ctx: &mut Context) {
        let function = self.region.deref(ctx).get_parent_op();
        self.state.wasm.append_operation(ctx, function, 0);
    }

    pub(crate) fn finish(mut self, ctx: &mut Context, results: Vec<Value>) {
        self.ret(ctx, results);
        self.attach(ctx);
    }

    /// Lower MIR function `mir` (not async) to a Wasm function with the same symbol.
    pub(crate) fn lower(
        ctx: &mut Context,
        state: &'s mut ModuleState<'e>,
        mir: &FuncOp,
    ) -> Result<FuncOp> {
        let symbol = mir.get_symbol_name(ctx);
        let throws = state.may_throw(&symbol);
        let effects = state
            .program_facts
            .function_summary(ctx, mir)
            .to_diag(ctx)?
            .effects;
        let (mir_params, mir_results) = crate::analysis::function_signature(ctx, mir);
        let params = values::signature(ctx, mir_params)?;
        let results = values::signature(ctx, mir_results)?;
        let mut signature_results = results.clone();
        if throws {
            signature_results.push(i32_type(ctx));
        }
        let fn_ty = FunctionType::get(ctx, params, signature_results);
        let function = FuncOp::new(ctx, symbol, fn_ty);
        let entry = function.get_entry_block(ctx);
        let mut lowering = FunctionLowering::glue(state, ctx, &function);
        lowering.throws = throws;
        lowering.atomic_construction = effects.atomic_construction;
        lowering.results = results;
        lowering.map_blocks(ctx, mir, Some(entry))?;
        lowering.enter_roots(ctx, mir, effects.may_collect())?;
        lowering.prepare_record_storage(ctx, mir)?;
        lowering
            .blocks
            .insert(mir.get_entry_block(ctx), lowering.block);
        lowering.translate(ctx, mir)?;
        Ok(function)
    }

    /// Create a Wasm block for every block of `mir` (the MIR entry maps to `entry` if given)
    /// and map block arguments. Returns the block of the MIR entry.
    pub(crate) fn map_blocks(
        &mut self,
        ctx: &mut Context,
        mir: &FuncOp,
        entry: Option<Ptr<BasicBlock>>,
    ) -> Result<Ptr<BasicBlock>> {
        let mir_blocks: Vec<_> = mir.get_region(ctx).deref(ctx).iter(ctx).collect();
        for (index, &mir_block) in mir_blocks.iter().enumerate() {
            let block = match entry {
                Some(entry) if index == 0 => entry,
                _ => {
                    let mir_types: Vec<_> = mir_block
                        .deref(ctx)
                        .arguments()
                        .map(|arg| arg.get_type(ctx))
                        .collect();
                    let types = values::signature(ctx, mir_types)?;
                    self.new_block(ctx, types)
                }
            };
            let logical: Vec<_> = mir_block.deref(ctx).arguments().collect();
            let physical: Vec<_> = block.deref(ctx).arguments().collect();
            self.bind_values(ctx, logical, physical)?;
            self.blocks.insert(mir_block, block);
        }
        Ok(self.blocks[&mir_blocks[0]])
    }

    /// Translate the ops of every block of `mir` (after [Self::map_blocks]). In a step
    /// function, values kept in the frame are stored where they are defined.
    pub(crate) fn translate(&mut self, ctx: &mut Context, mir: &FuncOp) -> Result<()> {
        let mir_blocks: Vec<_> =
            pliron::graph::traversals::region::DFSTraversal::new(ctx, &mir.get_region(ctx))
                .reverse_post_order()
                .collect();
        let live = self.state.live;
        for mir_block in mir_blocks {
            self.block = self.blocks[&mir_block];
            let args: Vec<_> = mir_block.deref(ctx).arguments().collect();
            self.root_frame.enter(ctx, live, mir_block);
            if let Some(frame) = &mut self.frame {
                // Predecessors clear dead slots at their terminators. Only their live
                // inputs can still occupy a slot as this block starts.
                frame.cleared.clear();
                frame.cleared.extend(frame.slots.keys().copied());
                for predecessor in mir_block.preds(ctx) {
                    if let Some(end) = predecessor.deref(ctx).get_tail() {
                        for value in live.before(end).values() {
                            frame.cleared.remove(&value);
                        }
                    }
                }
            }
            self.spill(ctx, &args)?;
            let mut index = 0;
            let mut next = mir_block.deref(ctx).get_head();
            while let Some(op) = next {
                next = op.deref(ctx).get_next();
                if Operation::is_op::<perry_mir::ForwardOp>(op, ctx)
                    && next.is_some_and(|ret| {
                        Operation::is_op::<perry_mir::ReturnOp>(ret, ctx)
                            && ret.deref(ctx).operands().eq(op.deref(ctx).results())
                    })
                {
                    self.forward_return(ctx, op)?;
                    break;
                }
                if next.is_none()
                    || perry_mir::is_any::<(perry_mir::AwaitOp, perry_mir::ForwardOp)>(ctx, op)
                {
                    self.clear_dead_frame_slots(ctx, live.before(op));
                }
                self.safe_point(ctx, op);
                let terminator = next.is_none();
                if terminator
                    && (self.frame.is_some() || !Operation::is_op::<perry_mir::ReturnOp>(op, ctx))
                {
                    // A synchronous return pops the whole frame before another collection.
                    self.root_frame.retire(index);
                    self.zero_stale_roots(ctx);
                }
                // `op; status = perry.caught`: route the exception of `op` to `status`.
                let caught = next.filter(|&op| Operation::is_op::<CaughtOp>(op, ctx));
                if caught.is_some() {
                    let mir_types: Vec<_> =
                        op.deref(ctx).results().map(|r| r.get_type(ctx)).collect();
                    let types = values::signature(ctx, mir_types)?;
                    let mut args = vec![i32_type(ctx)];
                    args.extend(types.iter().copied());
                    self.landing = Some((self.new_block(ctx, args), types));
                }
                let lowered = self.op(ctx, op).map_err(|err| {
                    let op_dyn = Operation::get_op_dyn(op, ctx);
                    err.with_fallback_span(perry_mir::source_span(ctx, op_dyn.as_ref()))
                        .with_internal_context(format!("lowering {}", op_dyn.get_opid()))
                });
                let landing = self.landing.take();
                lowered?;
                let results: Vec<_> = op.deref(ctx).results().collect();
                let caught = match (caught, landing) {
                    (Some(caught), Some((landing, _))) => {
                        let zero = self.i32_const(ctx, 0);
                        let mut args = vec![zero];
                        for result in &results {
                            args.extend(self.values[result].iter());
                        }
                        self.br(ctx, landing, args);
                        self.block = landing;
                        let landing_args: Vec<_> = landing.deref(ctx).arguments().collect();
                        let Some((&status, values)) = landing_args.split_first() else {
                            bail_internal!("a landing block starts with the status");
                        };
                        self.bind_values(ctx, results.iter().copied(), values.iter().copied())?;
                        Some((caught, status))
                    }
                    _ => None,
                };
                if !terminator {
                    self.root_frame.retire(index);
                }
                self.spill(ctx, &results)?;
                if let Some((caught, status)) = caught {
                    self.define(ctx, caught, status);
                    let results: Vec<_> = caught.deref(ctx).results().collect();
                    self.spill(ctx, &results)?;
                    next = caught.deref(ctx).get_next();
                    index += 1;
                }
                index += 1;
            }
        }
        Ok(())
    }

    /// Store the frame-resident values among `values`, just defined, into their frame slots
    /// and the rooted ones into their root slots.
    pub(crate) fn spill(&mut self, ctx: &mut Context, values: &[Value]) -> Result<()> {
        if let Some(frame) = &mut self.frame {
            for value in values {
                frame.cleared.remove(value);
            }
            let frame_value = frame.frame;
            let stores: Vec<_> = values
                .iter()
                .filter_map(|v| frame.slots.get(v).map(|slot| (*v, *slot)))
                .collect();
            for (value, slot) in stores {
                if let Some(&wasm) = self.values.get(&value) {
                    for ((offset, kind), carrier) in slot.iter().zip(wasm.iter()) {
                        self.store(ctx, kind, frame_value, offset, carrier);
                    }
                }
            }
        }
        self.root_definitions(ctx, values)
    }
}
