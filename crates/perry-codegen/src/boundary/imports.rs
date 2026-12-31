//! Canonical lowering of statically bound host calls.
use super::*;
use crate::{emit::memory, value::sentinel};
use perry_abi::layout::foreign as transfer;
use pliron::{context::Ptr, operation::Operation, r#type::Typed, utils::vec_exns::VecExtns};

pub(crate) fn foreign_call(body: &mut Body<'_, '_>, call: &perry_mir::ForeignOp) -> Result<()> {
    let op = call.get_operation();
    let name = call.binding(body.ctx);
    let binding = name.as_str();
    let import = body.state.bindings.get(binding).copied().ok_or_else(|| {
        diag!(
            codes::CONTRACT_MISMATCH,
            "WIT import {binding} is absent from the selected world"
        )
    })?;
    let signature = &import.signature;
    let operands: Vec<_> = op.deref(body.ctx).operands().collect();
    ensure_diag!(
        operands.len() == import.params.len(),
        codes::CONTRACT_MISMATCH,
        "WIT import argument count mismatch"
    );
    let values = operands
        .iter()
        .map(|mir| body.mapped(*mir))
        .collect::<Result<Vec<_>>>()?;
    let mut references = Vec::new();
    for (mir, &value) in operands.iter().zip(&values) {
        // A pending host call outlives the activation and captures its own roots.
        let rooted = body.roots.frame.slot(mir).is_some() || memory::frame_or_static(body, mir);
        if (import.asynchronous || !rooted) && is_traced(body.ctx, mir.get_type(body.ctx))? {
            references.push(value);
        }
    }
    let mark = if references.is_empty() {
        memory::root_mark(body)
    } else {
        memory::publish_roots(body, &references)?
    };
    let effects = import
        .params
        .iter()
        .map(|p| p.ty.lowering_effects())
        .fold(LoweringEffects::default(), LoweringEffects::then);
    let (mut borrowed, mut moved) = (None, None);
    if let (Some((first, rest)), Some(&owner)) = (import.params.split_first(), values.first())
        && let AbiKind::Resource { owned, .. } = first.ty.kind
        && rest.iter().all(|field| {
            !field
                .ty
                .lowering_effects()
                .handles
                .contains(Handles::RESOURCE)
        })
    {
        let in_flight = import.asynchronous
            || effects
                .handles
                .intersects(Handles::STREAM | Handles::FUTURE);
        borrowed = (!owned && !in_flight).then_some(owner);
        moved = (owned && effects.tracked.contains(Handles::RESOURCE)).then_some(owner);
    }
    let mut tracked = effects.tracked;
    if borrowed.is_some() || moved.is_some() {
        tracked.remove(Handles::RESOURCE);
    }
    resources::begin_boundary(body, tracked, Some(mark))?;
    let mut args = Vec::new();
    let param_area = import.indirect_size.map(|size| {
        let bytes = body.i32_const(size as i32);
        memory::alloc(body, bytes)
    });
    for (index, ((abi, mir), &value)) in
        import.params.iter().zip(&operands).zip(&values).enumerate()
    {
        let target = match param_area {
            Some(area) => Canonical::Memory(area, abi.offset),
            None => Canonical::Flat(&mut args),
        };
        if let AbiKind::Future { payload, anchor } = &abi.ty.kind
            && call.carries_fulfilled(body.ctx, index)
        {
            let handle = handles::lower_fulfilled_future(body, payload, anchor, *mir, value);
            let mut target = target;
            target.write(body, MemKind::I32, 0, handle);
        } else {
            lower::lower_abi(
                body,
                &abi.ty,
                BoundaryValue::Native(mir.get_type(body.ctx), value),
                target,
            )?;
        }
        if index == 0 {
            body.transaction.moved_owner = moved;
        }
    }
    if let Some(area) = param_area {
        args.push(area);
    }
    let area = if let Some(result) = &import.result
        && signature.retptr
    {
        let size = body.i32_const(result.size as i32);
        let area = memory::alloc(body, size);
        args.push(area);
        Some(area)
    } else {
        None
    };
    let transfer = if import.asynchronous {
        let owners = body.runtime(Runtime::RootsCapture, vec![mark]);
        let size = body.i32_const(transfer::SIZE as i32);
        let shape = body
            .state
            .data
            .pointer_shape(&[transfer::AREA, transfer::OWNERS]);
        let shape = body.i32_const(shape as i32);
        let transfer = body.runtime(Runtime::GcAlloc, vec![size, shape]);
        let index = body
            .state
            .foreign_transfers
            .iter()
            .position(|import| import.binding == binding)
            .unwrap_or_else(|| body.state.foreign_transfers.push_back(import));
        let kind = body.i32_const(index as i32);
        let area = area.unwrap_or_else(|| body.i32_const(0));
        body.store(MemKind::I32, transfer, transfer::AREA, area);
        body.store(MemKind::I32, transfer, transfer::OWNERS, owners);
        body.store(MemKind::I32, transfer, transfer::KIND, kind);
        let scope = body.transaction.scope.unwrap_or_else(|| body.i32_const(0));
        body.store(MemKind::I32, transfer, transfer::SCOPE, scope);
        memory::publish_root(body, transfer);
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
    resources::commit_resources(body);
    if let Some(transfer) = transfer {
        // An async lowering returns its subtask status.
        let status =
            body.preserving_task(|b| b.host(ValueHost::Foreign(foreign, WasmType::I32), args));
        body.transaction = crate::emit::BoundaryRollback::default();
        let ty = perry_mir::TransferType::get(body.ctx).into();
        let promise = memory::new_promise(body, ty)?;
        let mask = body.i32_const(15);
        let state = body.num(NumOpcode::I32And, vec![status, mask]);
        let two = body.i32_const(2);
        let returned = body.num(NumOpcode::I32Eq, vec![state, two]);
        let bits = body.slot_bits(transfer);
        let later = body.enter_if(returned);
        let done = body.new_block(vec![]);
        body.runtime_void(Runtime::PromiseResolve, vec![promise, bits]);
        body.br(done, vec![]);
        body.block = later;
        let four = body.i32_const(4);
        let handle = body.num(NumOpcode::I32ShrU, vec![status, four]);
        body.runtime_void(Runtime::ForeignRegister, vec![handle, promise, bits]);
        body.runtime_void(Runtime::TaskJoin, vec![handle]);
        body.br(done, vec![]);
        body.block = done;
        body.define(op, promise);
    } else {
        // A synchronous lowering returns one flat result directly; none, or more through
        // `area`.
        let result = body.preserving_task(|b| match signature.results.as_slice() {
            &[flat] => Some(b.host(ValueHost::Foreign(foreign, flat), args)),
            _ => {
                b.host_void(EffectHost::Foreign(foreign), args);
                None
            }
        });
        body.transaction.roots = None;
        if let Some(abi) = &import.result {
            let mut slots = result.as_slice();
            let source = match area {
                Some(area) => Canonical::Memory(area, 0),
                None => Canonical::Flat(&mut slots),
            };
            lift_foreign_result(body, op, abi, source)?;
        }
    }
    if let Some(owner) = borrowed {
        body.runtime_void(Runtime::ResourceBorrowLeave, vec![owner]);
    }
    resources::finish_resources(body);
    memory::reset_roots(body, mark);
    Ok(())
}

fn lift_foreign_result(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    abi: &AbiType,
    source: Canonical<&mut &[Value]>,
) -> Result<()> {
    let result = op.deref(body.ctx).get_result(0);
    let ty = result.get_type(body.ctx);
    let value = if result.num_uses(body.ctx) == 0 && !abi.has_handles() {
        lift::discard_imported(body, abi, source)?;
        body.zero(wasm_type(body.ctx, ty)?)
    } else if let Canonical::Memory(area, offset) = source
        && let AbiKind::Sum(sum @ SumLayout::Variant(..)) = &abi.kind
        && !abi.has_handles()
        && result.uses(body.ctx).iter().all(|use_| {
            Operation::get_op::<perry_mir::VariantTagOp>(use_.user_op(), body.ctx).is_some()
        })
        && let Some(variant) = perry_mir::typed::<perry_mir::VariantType>(body.ctx, ty)
        && sum.cases().all(|(name, payload)| {
            variant
                .deref(body.ctx)
                .case(name)
                .is_some_and(|mir| mir.is_some() == payload.is_some())
        })
    {
        // Each table slot has the same initial tag field as a full variant object.
        const { assert!(perry_abi::layout::variant::TAG == 0) };
        lift::discard_imported(body, abi, Canonical::Memory(area, offset))?;
        let tag = body.load(sum.discriminant()?, area, offset);
        sums::tag_slot(body, sum, tag)
    } else {
        lift::lift_abi(body, abi, ty, source)?
    };
    body.define(op, value);
    Ok(())
}

fn finish_transfer_scope(body: &mut Body<'_, '_>, transfer: Value) {
    let scope = body.load(MemKind::I32, transfer, transfer::SCOPE);
    let done = body.enter_if(scope);
    body.runtime_void(Runtime::ResourceScopeFinish, vec![scope]);
    let zero = body.i32_const(0);
    body.store(MemKind::I32, transfer, transfer::SCOPE, zero);
    resources::drain_resources(body);
    body.br(done, vec![]);
    body.block = done;
}

pub(crate) fn foreign_finish(
    body: &mut Body<'_, '_>,
    op: Ptr<Operation>,
    binding: &str,
) -> Result<()> {
    let import = body.state.bindings.get(binding).copied().ok_or_else(|| {
        diag!(
            codes::CONTRACT_MISMATCH,
            "WIT import {binding} is absent from the selected world"
        )
    })?;
    let transfer = body.operand(op, 0)?;
    let mir = op.deref(body.ctx).get_result(0).get_type(body.ctx);
    if let Some(abi) = &import.result {
        let area = body.load(MemKind::I32, transfer, transfer::AREA);
        lift_foreign_result(body, op, abi, Canonical::Memory(area, 0))?;
    } else {
        let value = sentinel::undefined(body, mir)?;
        body.define(op, value);
    }
    let zero = body.i32_const(0);
    body.store(MemKind::I32, transfer, transfer::AREA, zero);
    body.store(MemKind::I32, transfer, transfer::OWNERS, zero);
    finish_transfer_scope(body, transfer);
    Ok(())
}

/// Release canonical result payload buffers before detaching the transfer when acknowledged
/// cancellation races a returned result.
pub(super) fn cleanup_foreign(body: &mut Body<'_, '_>) -> Result<()> {
    if body.state.foreign_transfers.is_empty() {
        return Ok(());
    }
    let next = body.new_block(vec![]);
    body.br(next, vec![]);
    body.block = next;
    let transfer = body.runtime(Runtime::ForeignCancelled, vec![]);
    let done = body.enter_if(transfer);
    let returned = body.load(MemKind::I32, transfer, transfer::RETURNED);
    let clear = body.enter_if(returned);
    let kind = body.load(MemKind::I32, transfer, transfer::KIND);
    let area = body.load(MemKind::I32, transfer, transfer::AREA);
    for (index, import) in body.state.foreign_transfers.clone().into_iter().enumerate() {
        let index = body.i32_const(index as i32);
        let matches = body.num(NumOpcode::I32Eq, vec![kind, index]);
        let other = body.enter_if(matches);
        if let Some(abi) = &import.result {
            lift::discard_imported(body, abi, Canonical::Memory(area, 0))?;
        }
        body.br(clear, vec![]);
        body.block = other;
    }
    body.trap();
    body.block = clear;
    finish_transfer_scope(body, transfer);
    let zero = body.i32_const(0);
    body.store(MemKind::I32, transfer, transfer::AREA, zero);
    body.store(MemKind::I32, transfer, transfer::OWNERS, zero);
    body.br(next, vec![]);
    body.block = done;
    Ok(())
}
