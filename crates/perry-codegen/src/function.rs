//! Translate MIR blocks in reverse post-order.
mod aggregates;
pub(crate) mod async_split;
mod compare;
mod dates;
mod intrinsics;
mod ops;
mod suspend;
mod temporal;

use crate::{
    emit::{Body, image::ModuleState, memory},
    repr::i32_type,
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

/// Lower MIR function `mir` (not async) to a Wasm function with the same symbol.
pub(crate) fn lower(ctx: &mut Context, state: &mut ModuleState, mir: &FuncOp) -> Result<FuncOp> {
    let symbol = mir.get_symbol_name(ctx);
    let throws = state.may_throw(&symbol);
    let effects = state
        .program_facts
        .function_summary(ctx, mir)
        .to_diag(ctx)?
        .effects;
    let (mir_params, mir_results) = crate::analysis::function_signature(ctx, mir);
    let params = crate::repr::signature(ctx, mir_params)?;
    let results = crate::repr::signature(ctx, mir_results)?;
    let mut signature_results = results.clone();
    if throws {
        signature_results.push(i32_type(ctx));
    }
    let fn_ty = FunctionType::get(ctx, params, signature_results);
    let function = FuncOp::new(ctx, symbol, fn_ty);
    let mut lowering = Body::new(state, ctx, function);
    let entry = lowering.block;
    lowering.exits.throws = throws;
    lowering.storage.atomic = effects.atomic_construction;
    lowering.exits.results = results;
    map_blocks(&mut lowering, mir, entry)?;
    memory::enter_roots(&mut lowering, mir)?;
    if effects.may_collect() {
        memory::keep_root_mark(&mut lowering);
    }
    memory::prepare_record_storage(&mut lowering, mir)?;
    lowering
        .map
        .blocks
        .insert(mir.get_entry_block(lowering.ctx), lowering.block);
    translate(&mut lowering, mir)?;
    Ok(lowering.function)
}

/// Map the MIR entry to `entry` and every other block of `mir` to a new Wasm block, with
/// their arguments.
pub(crate) fn map_blocks(
    body: &mut Body<'_, '_>,
    mir: &FuncOp,
    entry: Ptr<BasicBlock>,
) -> Result<()> {
    let mir_entry = mir.get_entry_block(body.ctx);
    let mir_blocks: Vec<_> = mir
        .get_region(body.ctx)
        .deref(body.ctx)
        .iter(body.ctx)
        .collect();
    for mir_block in mir_blocks {
        let block = if mir_block == mir_entry {
            entry
        } else {
            let mir_types: Vec<_> = mir_block
                .deref(body.ctx)
                .arguments()
                .map(|arg| arg.get_type(body.ctx))
                .collect();
            let types = crate::repr::signature(body.ctx, mir_types)?;
            body.new_block(types)
        };
        let logical: Vec<_> = mir_block.deref(body.ctx).arguments().collect();
        let physical: Vec<_> = block.deref(body.ctx).arguments().collect();
        body.bind_values(logical, physical)?;
        body.map.blocks.insert(mir_block, block);
    }
    Ok(())
}

/// Translate the ops of every block of `mir` (after [map_blocks]). In a step
/// function, values kept in the frame are stored where they are defined.
pub(crate) fn translate(body: &mut Body<'_, '_>, mir: &FuncOp) -> Result<()> {
    let mir_blocks: Vec<_> =
        pliron::graph::traversals::region::DFSTraversal::new(body.ctx, &mir.get_region(body.ctx))
            .reverse_post_order()
            .collect();
    let live = body.state.live;
    for mir_block in mir_blocks {
        body.block = body.lowered_block(mir_block)?;
        let args: Vec<_> = mir_block.deref(body.ctx).arguments().collect();
        body.roots.frame.enter(body.ctx, live, mir_block);
        if let Some(frame) = &mut body.frame {
            // Predecessors clear dead slots at their terminators. Only their live
            // inputs can still occupy a slot as this block starts.
            frame.cleared.clear();
            frame.cleared.extend(frame.slots.keys().copied());
            for predecessor in mir_block.preds(body.ctx) {
                if let Some(end) = predecessor.deref(body.ctx).get_tail() {
                    for value in live.before(end).values() {
                        frame.cleared.remove(&value);
                    }
                }
            }
        }
        spill(body, &args)?;
        let mut index = 0;
        let mut next = mir_block.deref(body.ctx).get_head();
        while let Some(op) = next {
            next = op.deref(body.ctx).get_next();
            if Operation::is_op::<perry_mir::ForwardOp>(op, body.ctx)
                && next.is_some_and(|ret| {
                    Operation::is_op::<perry_mir::ReturnOp>(ret, body.ctx)
                        && ret
                            .deref(body.ctx)
                            .operands()
                            .eq(op.deref(body.ctx).results())
                })
            {
                suspend::forward_return(body, op)?;
                break;
            }
            if next.is_none()
                || perry_mir::is_any::<(perry_mir::AwaitOp, perry_mir::ForwardOp)>(body.ctx, op)
            {
                memory::clear_dead_frame_slots(body, live.before(op));
            }
            memory::safe_point(body, op);
            let terminator = next.is_none();
            if terminator
                && (body.frame.is_some() || !Operation::is_op::<perry_mir::ReturnOp>(op, body.ctx))
            {
                // A synchronous return pops the whole frame before another collection.
                body.roots.frame.retire(index);
                memory::zero_stale_roots(body);
            }
            // `op; status = perry.caught`: route the exception of `op` to `status`.
            let caught = next.filter(|&op| Operation::is_op::<CaughtOp>(op, body.ctx));
            if caught.is_some() {
                let mir_types: Vec<_> = op
                    .deref(body.ctx)
                    .results()
                    .map(|r| r.get_type(body.ctx))
                    .collect();
                let types = crate::repr::signature(body.ctx, mir_types)?;
                let mut args = vec![i32_type(body.ctx)];
                args.extend(types.iter().copied());
                body.exits.landing = Some((body.new_block(args), types));
            }
            let lowered = ops::op(body, op).map_err(|err| {
                let op_dyn = Operation::get_op_dyn(op, body.ctx);
                err.with_fallback_span(perry_mir::source_span(body.ctx, op_dyn.as_ref()))
                    .with_internal_context(format!("lowering {}", op_dyn.get_opid()))
            });
            let landing = body.exits.landing.take();
            lowered?;
            let results: Vec<_> = op.deref(body.ctx).results().collect();
            let caught = match (caught, landing) {
                (Some(caught), Some((landing, _))) => {
                    let zero = body.i32_const(0);
                    let mut args = vec![zero];
                    for &result in &results {
                        args.push(body.defined(result)?);
                    }
                    body.br(landing, args);
                    body.block = landing;
                    let landing_args: Vec<_> = landing.deref(body.ctx).arguments().collect();
                    let Some((&status, values)) = landing_args.split_first() else {
                        bail_internal!("a landing block starts with the status");
                    };
                    body.bind_values(results.iter().copied(), values.iter().copied())?;
                    Some((caught, status))
                }
                _ => None,
            };
            if !terminator {
                body.roots.frame.retire(index);
            }
            spill(body, &results)?;
            if let Some((caught, status)) = caught {
                body.define(caught, status);
                let results: Vec<_> = caught.deref(body.ctx).results().collect();
                spill(body, &results)?;
                next = caught.deref(body.ctx).get_next();
                index += 1;
            }
            index += 1;
        }
    }
    Ok(())
}

/// Store the frame-resident values among `values`, just defined, into their frame slots
/// and the rooted ones into their root slots.
fn spill(body: &mut Body<'_, '_>, values: &[Value]) -> Result<()> {
    for value in values {
        if let Some(frame) = &mut body.frame {
            frame.cleared.remove(value);
            if let Some(&(offset, kind)) = frame.slots.get(value)
                && let Some(&wasm) = body.map.values.get(value)
            {
                let base = frame.frame;
                body.store(kind, base, offset, wasm);
            }
        }
    }
    memory::root_definitions(body, values)
}
