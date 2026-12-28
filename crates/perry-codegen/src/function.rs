//! The lowering of one function: its builder state, the mapping of MIR blocks and values,
//! and the translation of its ops in reverse post-order.
use crate::{
    image::ModuleState,
    repr::i32_type,
    values::{self},
};
use perry_mir::{CaughtOp, PlironResultExt as _};
use perry_wit_diagnostics::{Result, bail_internal};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{OneRegionInterface, SymbolOpInterface},
        ops::FuncOp,
        types::FunctionType,
    },
    context::{Context, Ptr},
    linked_list::{ContainsLinkedList, LinkedList},
    operation::Operation,
    r#type::Typed,
    value::Value,
};

use crate::body::Body;
/// Lower MIR function `mir` (not async) to a Wasm function with the same symbol.
pub(crate) fn lower(
    ctx: &mut Context,
    state: &mut ModuleState<'_>,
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
    let mut lowering = Body::glue(state, ctx, &function);
    lowering.exits.throws = throws;
    lowering.storage.atomic = effects.atomic_construction;
    lowering.exits.results = results;
    map_blocks(&mut lowering, ctx, mir, Some(entry))?;
    crate::memory::enter_roots(&mut lowering, ctx, mir, effects.may_collect())?;
    crate::memory::prepare_record_storage(&mut lowering, ctx, mir)?;
    lowering
        .map
        .blocks
        .insert(mir.get_entry_block(ctx), lowering.cursor.block);
    translate(&mut lowering, ctx, mir)?;
    Ok(function)
}

/// Create a Wasm block for every block of `mir` (the MIR entry maps to `entry` if given)
/// and map block arguments. Returns the block of the MIR entry.
pub(crate) fn map_blocks(
    body: &mut Body<'_, '_>,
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
                body.cursor.new_block(ctx, types)
            }
        };
        let logical: Vec<_> = mir_block.deref(ctx).arguments().collect();
        let physical: Vec<_> = block.deref(ctx).arguments().collect();
        body.bind_values(ctx, logical, physical)?;
        body.map.blocks.insert(mir_block, block);
    }
    Ok(body.map.blocks[&mir_blocks[0]])
}

/// Translate the ops of every block of `mir` (after [map_blocks]). In a step
/// function, values kept in the frame are stored where they are defined.
pub(crate) fn translate(body: &mut Body<'_, '_>, ctx: &mut Context, mir: &FuncOp) -> Result<()> {
    let mir_blocks: Vec<_> =
        pliron::graph::traversals::region::DFSTraversal::new(ctx, &mir.get_region(ctx))
            .reverse_post_order()
            .collect();
    let live = body.state.live;
    for mir_block in mir_blocks {
        body.cursor.block = body.map.blocks[&mir_block];
        let args: Vec<_> = mir_block.deref(ctx).arguments().collect();
        body.roots.frame.enter(ctx, live, mir_block);
        if let Some(frame) = &mut body.frame {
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
        spill(body, ctx, &args)?;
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
                crate::suspend::forward_return(body, ctx, op)?;
                break;
            }
            if next.is_none()
                || perry_mir::is_any::<(perry_mir::AwaitOp, perry_mir::ForwardOp)>(ctx, op)
            {
                crate::memory::clear_dead_frame_slots(body, ctx, live.before(op));
            }
            crate::memory::safe_point(body, ctx, op);
            let terminator = next.is_none();
            if terminator
                && (body.frame.is_some() || !Operation::is_op::<perry_mir::ReturnOp>(op, ctx))
            {
                // A synchronous return pops the whole frame before another collection.
                body.roots.frame.retire(index);
                crate::memory::zero_stale_roots(body, ctx);
            }
            // `op; status = perry.caught`: route the exception of `op` to `status`.
            let caught = next.filter(|&op| Operation::is_op::<CaughtOp>(op, ctx));
            if caught.is_some() {
                let mir_types: Vec<_> = op.deref(ctx).results().map(|r| r.get_type(ctx)).collect();
                let types = values::signature(ctx, mir_types)?;
                let mut args = vec![i32_type(ctx)];
                args.extend(types.iter().copied());
                body.exits.landing = Some((body.cursor.new_block(ctx, args), types));
            }
            let lowered = crate::ops::op(body, ctx, op).map_err(|err| {
                let op_dyn = Operation::get_op_dyn(op, ctx);
                err.with_fallback_span(perry_mir::source_span(ctx, op_dyn.as_ref()))
                    .with_internal_context(format!("lowering {}", op_dyn.get_opid()))
            });
            let landing = body.exits.landing.take();
            lowered?;
            let results: Vec<_> = op.deref(ctx).results().collect();
            let caught = match (caught, landing) {
                (Some(caught), Some((landing, _))) => {
                    let zero = body.cursor.i32_const(ctx, 0);
                    let mut args = vec![zero];
                    for result in &results {
                        args.extend(body.map.values[result].iter());
                    }
                    body.cursor.br(ctx, landing, args);
                    body.cursor.block = landing;
                    let landing_args: Vec<_> = landing.deref(ctx).arguments().collect();
                    let Some((&status, values)) = landing_args.split_first() else {
                        bail_internal!("a landing block starts with the status");
                    };
                    body.bind_values(ctx, results.iter().copied(), values.iter().copied())?;
                    Some((caught, status))
                }
                _ => None,
            };
            if !terminator {
                body.roots.frame.retire(index);
            }
            spill(body, ctx, &results)?;
            if let Some((caught, status)) = caught {
                body.define(ctx, caught, status);
                let results: Vec<_> = caught.deref(ctx).results().collect();
                spill(body, ctx, &results)?;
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
fn spill(body: &mut Body<'_, '_>, ctx: &mut Context, values: &[Value]) -> Result<()> {
    if let Some(frame) = &mut body.frame {
        for value in values {
            frame.cleared.remove(value);
        }
        let frame_value = frame.frame;
        let stores: Vec<_> = values
            .iter()
            .filter_map(|v| frame.slots.get(v).map(|slot| (*v, *slot)))
            .collect();
        for (value, slot) in stores {
            if let Some(&wasm) = body.map.values.get(&value) {
                for ((offset, kind), carrier) in slot.iter().zip(wasm.iter()) {
                    body.cursor.store(ctx, kind, frame_value, offset, carrier);
                }
            }
        }
    }
    crate::memory::root_definitions(body, ctx, values)
}
