//! Canonical lowering of statically bound host calls.
use super::*;
use perry_abi::layout::foreign as transfer;
use pliron::{context::Ptr, operation::Operation, r#type::Typed, utils::vec_exns::VecExtns};

pub(crate) fn foreign_call(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    call: &perry_mir::ForeignOp,
) -> Result<()> {
    let op = call.get_operation();
    let name = call.binding(ctx);
    let binding = name.as_str();
    let import = body.state.bindings.get(binding).copied().ok_or_else(|| {
        diag!(
            codes::CONTRACT_MISMATCH,
            "WIT import {binding} is absent from the selected world"
        )
    })?;
    let signature = &import.signature;
    let operands: Vec<_> = op.deref(ctx).operands().collect();
    ensure_diag!(
        operands.len() == import.params.len(),
        codes::CONTRACT_MISMATCH,
        "WIT import argument count mismatch"
    );
    let values = operands
        .iter()
        .map(|mir| body.mapped_value(ctx, *mir))
        .collect::<Result<Vec<_>>>()?;
    let mut references = Vec::new();
    for (mir, value) in operands.iter().zip(&values) {
        // A pending host call outlives the activation and captures its own roots.
        let rooted =
            body.roots.frame.slot(mir).is_some() || crate::memory::frame_or_static(body, ctx, mir);
        if (import.asynchronous || !rooted) && repr(ctx, mir.get_type(ctx))? == Repr::Ref {
            references.push(value.scalar()?);
        }
    }
    let mark = if references.is_empty() {
        crate::memory::root_mark(body, ctx)
    } else {
        crate::memory::publish_roots(body, ctx, &references)?
    };
    let effects = import
        .params
        .iter()
        .map(|p| p.ty.lowering_effects())
        .fold(LoweringEffects::default(), LoweringEffects::then);
    let single_resource = import.params.split_first().and_then(|(first, rest)| {
        if let AbiKind::Resource { owned, .. } = first.ty.kind
            && rest.iter().all(|field| {
                !field
                    .ty
                    .lowering_effects()
                    .handles
                    .contains(Handles::RESOURCE)
            })
        {
            Some(owned)
        } else {
            None
        }
    });
    let single_borrow = single_resource == Some(false)
        && !import.asynchronous
        && !effects
            .handles
            .intersects(Handles::STREAM | Handles::FUTURE);
    let single_move = single_resource == Some(true) && effects.tracked.contains(Handles::RESOURCE);
    let mut tracked = effects.tracked;
    if single_borrow || single_move {
        tracked.remove(Handles::RESOURCE);
    }
    crate::boundary::resources::begin_boundary(body, ctx, tracked, Some(mark))?;
    body.roots.canonical_borrows = true;
    let mut args = Vec::new();
    let param_area = import.indirect_size.map(|size| {
        let bytes = body.cursor.i32_const(ctx, size as i32);
        crate::memory::alloc(body, ctx, bytes)
    });
    for (index, ((abi, mir), value)) in import.params.iter().zip(&operands).zip(&values).enumerate()
    {
        let target = match param_area {
            Some(area) => Canonical::Memory(area, abi.offset),
            None => Canonical::Flat(&mut args),
        };
        if let AbiKind::Future { payload, anchor } = &abi.ty.kind
            && call.carries_fulfilled(ctx, index)
        {
            let handle = crate::boundary::handles::lower_fulfilled_future(
                body, ctx, payload, anchor, *mir, *value,
            );
            let mut target = target;
            target.write(&mut body.cursor, ctx, MemKind::I32, 0, handle);
        } else {
            crate::boundary::lower::lower_abi(
                body,
                ctx,
                &abi.ty,
                BoundaryValue::Native(mir.get_type(ctx), *value),
                target,
            )?;
        }
        if index == 0 && single_move {
            body.boundary.moved_owner = Some(value.scalar()?);
        }
    }
    if let Some(area) = param_area {
        args.push(area);
    }
    let area = if let Some(result) = &import.result
        && signature.retptr
    {
        let size = body.cursor.i32_const(ctx, result.size as i32);
        let area = crate::memory::alloc(body, ctx, size);
        args.push(area);
        Some(area)
    } else {
        None
    };
    let transfer = if import.asynchronous {
        let owners = body.runtime(ctx, Runtime::RootsCapture, vec![mark]);
        let size = body.cursor.i32_const(ctx, transfer::SIZE as i32);
        let shape = body
            .state
            .data
            .pointer_shape(&[transfer::AREA, transfer::OWNERS]);
        let shape = body.cursor.i32_const(ctx, shape as i32);
        let transfer = body.runtime(ctx, Runtime::GcAlloc, vec![size, shape]);
        let index = body
            .state
            .foreign_transfers
            .iter()
            .position(|import| import.binding == binding)
            .unwrap_or_else(|| body.state.foreign_transfers.push_back(import));
        let kind = body.cursor.i32_const(ctx, index as i32);
        let area = area.unwrap_or_else(|| body.cursor.i32_const(ctx, 0));
        body.cursor
            .store(ctx, MemKind::I32, transfer, transfer::AREA, area);
        body.cursor
            .store(ctx, MemKind::I32, transfer, transfer::OWNERS, owners);
        body.cursor
            .store(ctx, MemKind::I32, transfer, transfer::KIND, kind);
        let scope = body
            .boundary
            .scope
            .unwrap_or_else(|| body.cursor.i32_const(ctx, 0));
        body.cursor
            .store(ctx, MemKind::I32, transfer, transfer::SCOPE, scope);
        crate::memory::publish_root(body, ctx, transfer);
        Some(transfer)
    } else {
        None
    };
    let name = if import.asynchronous {
        format!("[async-lower]{}", import.name)
    } else {
        import.name.clone()
    };
    let foreign = Foreign {
        module: import.module.clone(),
        name,
        params: signature.params.clone(),
    };
    crate::boundary::resources::commit_resources(body, ctx);
    if let Some(transfer) = transfer {
        // An async lowering returns its subtask status.
        let status = body.preserving_task(ctx, |b, ctx| {
            b.host(ctx, ValueHost::Foreign(foreign, WasmType::I32), args)
        });
        body.roots.canonical_borrows = false;
        body.boundary = crate::body::BoundaryRollback::default();
        let ty = perry_mir::TransferType::get(ctx).into();
        let promise = crate::memory::new_promise(body, ctx, ty)?;
        let mask = body.cursor.i32_const(ctx, 15);
        let state = body.cursor.num(ctx, NumOpcode::I32And, vec![status, mask]);
        let two = body.cursor.i32_const(ctx, 2);
        let returned = body.cursor.num(ctx, NumOpcode::I32Eq, vec![state, two]);
        let bits = body.cursor.slot_bits(ctx, transfer);
        let later = body.cursor.enter_if(ctx, returned);
        let done = body.cursor.new_block(ctx, vec![]);
        body.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
        body.cursor.br(ctx, done, vec![]);
        body.cursor.block = later;
        let four = body.cursor.i32_const(ctx, 4);
        let handle = body.cursor.num(ctx, NumOpcode::I32ShrU, vec![status, four]);
        body.runtime_void(ctx, Runtime::ForeignRegister, vec![handle, promise, bits]);
        body.runtime_void(ctx, Runtime::TaskJoin, vec![handle]);
        body.cursor.br(ctx, done, vec![]);
        body.cursor.block = done;
        body.define(ctx, op, promise);
    } else {
        // A synchronous lowering returns one flat result directly; none, or more through
        // `area`.
        let result = body.preserving_task(ctx, |b, ctx| match signature.results.as_slice() {
            &[flat] => Some(b.host(ctx, ValueHost::Foreign(foreign, flat), args)),
            _ => {
                b.host_void(ctx, EffectHost::Foreign(foreign), args);
                None
            }
        });
        body.roots.canonical_borrows = false;
        if let Some(abi) = &import.result {
            let mut slots = result.as_slice();
            let source = match area {
                Some(area) => Canonical::Memory(area, 0),
                None => Canonical::Flat(&mut slots),
            };
            lift_foreign_result(body, ctx, op, abi, source)?;
        }
    }
    if single_borrow {
        let owner = values[0].scalar()?;
        body.runtime_void(ctx, Runtime::ResourceBorrowLeave, vec![owner]);
    }
    crate::boundary::resources::finish_resources(body, ctx);
    crate::memory::reset_roots(body, ctx, mark);
    Ok(())
}

fn lift_foreign_result(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    abi: &AbiType,
    source: Canonical<&mut &[Value]>,
) -> Result<()> {
    let result = op.deref(ctx).get_result(0);
    let ty = result.get_type(ctx);
    let value = if result.num_uses(ctx) == 0 && !abi.has_handles() {
        crate::boundary::lift::discard_imported(body, ctx, abi, source)?;
        body.cursor.zero(ctx, wasm_type(ctx, ty)?)
    } else if let Canonical::Memory(area, offset) = source
        && let AbiKind::Sum(sum @ SumLayout::Variant(..)) = &abi.kind
        && !abi.has_handles()
        && result
            .uses(ctx)
            .iter()
            .all(|use_| Operation::get_op::<perry_mir::VariantTagOp>(use_.user_op(), ctx).is_some())
        && let Some(variant) = perry_mir::typed::<perry_mir::VariantType>(ctx, ty)
        && sum.cases().all(|(name, payload)| {
            variant
                .deref(ctx)
                .case(name)
                .is_some_and(|mir| mir.is_some() == payload.is_some())
        })
    {
        // Each table slot has the same initial tag field as a full variant object.
        const { assert!(perry_abi::layout::variant::TAG == 0) };
        crate::boundary::lift::discard_imported(body, ctx, abi, Canonical::Memory(area, offset))?;
        let tag = body.cursor.load(ctx, sum.discriminant()?, area, offset);
        crate::boundary::sums::tag_slot(body, ctx, sum, tag)
    } else {
        crate::boundary::lift::lift_abi(body, ctx, abi, ty, source)?
    };
    body.define(ctx, op, value);
    Ok(())
}

fn finish_transfer_scope(body: &mut Body<'_, '_>, ctx: &mut Context, transfer: Value) {
    let scope = body
        .cursor
        .load(ctx, MemKind::I32, transfer, transfer::SCOPE);
    let done = body.cursor.enter_if(ctx, scope);
    body.runtime_void(ctx, Runtime::ResourceScopeFinish, vec![scope]);
    let zero = body.cursor.i32_const(ctx, 0);
    body.cursor
        .store(ctx, MemKind::I32, transfer, transfer::SCOPE, zero);
    crate::boundary::resources::drain_resources(body, ctx);
    body.cursor.br(ctx, done, vec![]);
    body.cursor.block = done;
}

pub(crate) fn foreign_finish(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    op: Ptr<Operation>,
    binding: &str,
) -> Result<()> {
    let import = body.state.bindings.get(binding).copied().ok_or_else(|| {
        diag!(
            codes::CONTRACT_MISMATCH,
            "WIT import {binding} is absent from the selected world"
        )
    })?;
    let transfer = body.operand(ctx, op, 0)?;
    let mir = op.deref(ctx).get_result(0).get_type(ctx);
    if let Some(abi) = &import.result {
        let area = body
            .cursor
            .load(ctx, MemKind::I32, transfer, transfer::AREA);
        lift_foreign_result(body, ctx, op, abi, Canonical::Memory(area, 0))?;
    } else {
        let value = crate::sentinel::undefined(&mut body.cursor, ctx, mir)?;
        body.define(ctx, op, value);
    }
    let zero = body.cursor.i32_const(ctx, 0);
    body.cursor
        .store(ctx, MemKind::I32, transfer, transfer::AREA, zero);
    body.cursor
        .store(ctx, MemKind::I32, transfer, transfer::OWNERS, zero);
    finish_transfer_scope(body, ctx, transfer);
    Ok(())
}

/// Release canonical result payload buffers before detaching the transfer when acknowledged
/// cancellation races a returned result.
pub(super) fn cleanup_foreign(body: &mut Body<'_, '_>, ctx: &mut Context) -> Result<()> {
    if body.state.foreign_transfers.is_empty() {
        return Ok(());
    }
    let next = body.cursor.new_block(ctx, vec![]);
    body.cursor.br(ctx, next, vec![]);
    body.cursor.block = next;
    let transfer = body.runtime(ctx, Runtime::ForeignCancelled, vec![]);
    let done = body.cursor.enter_if(ctx, transfer);
    let returned = body
        .cursor
        .load(ctx, MemKind::I32, transfer, transfer::RETURNED);
    let clear = body.cursor.enter_if(ctx, returned);
    let kind = body
        .cursor
        .load(ctx, MemKind::I32, transfer, transfer::KIND);
    let area = body
        .cursor
        .load(ctx, MemKind::I32, transfer, transfer::AREA);
    for index in 0..body.state.foreign_transfers.len() {
        let import = body.state.foreign_transfers[index];
        let index = body.cursor.i32_const(ctx, index as i32);
        let matches = body.cursor.num(ctx, NumOpcode::I32Eq, vec![kind, index]);
        let other = body.cursor.enter_if(ctx, matches);
        if let Some(abi) = &import.result {
            crate::boundary::lift::discard_imported(body, ctx, abi, Canonical::Memory(area, 0))?;
        }
        body.cursor.br(ctx, clear, vec![]);
        body.cursor.block = other;
    }
    body.cursor.trap(ctx);
    body.cursor.block = clear;
    finish_transfer_scope(body, ctx, transfer);
    let zero = body.cursor.i32_const(ctx, 0);
    body.cursor
        .store(ctx, MemKind::I32, transfer, transfer::AREA, zero);
    body.cursor
        .store(ctx, MemKind::I32, transfer, transfer::OWNERS, zero);
    body.cursor.br(ctx, next, vec![]);
    body.cursor.block = done;
    Ok(())
}
