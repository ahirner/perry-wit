//! Canonical lowering of statically bound host calls.
use super::{
    resources::{Handles, LoweringEffects},
    *,
};
use perry_abi::layout::foreign as transfer;
use pliron::{context::Ptr, operation::Operation, r#type::Typed, utils::vec_exns::VecExtns};

impl FunctionLowering<'_, '_> {
    pub(crate) fn foreign_call(
        &mut self,
        ctx: &mut Context,
        call: &perry_mir::ForeignOp,
    ) -> Result<()> {
        let op = call.get_operation();
        let name = call.binding(ctx);
        let binding = name.as_str();
        let import = self.state.bindings.get(binding).copied().ok_or_else(|| {
            diag!(
                codes::CONTRACT_MISMATCH,
                "WIT import {binding} is absent from the selected world"
            )
        })?;
        let signature = match &import.kind {
            ImportKind::Function(signature) => signature,
            ImportKind::Resource { key, operation } => {
                return self.resource_helper(ctx, op, *key, *operation);
            }
        };
        let operands: Vec<_> = op.deref(ctx).operands().collect();
        ensure_diag!(
            operands.len() == import.params.len(),
            codes::CONTRACT_MISMATCH,
            "WIT import argument count mismatch"
        );
        let values = operands
            .iter()
            .map(|mir| self.mapped_value(ctx, *mir))
            .collect::<Result<Vec<_>>>()?;
        let mut references = Vec::new();
        for (mir, value) in operands.iter().zip(&values) {
            // A pending host call outlives the activation and captures its own roots.
            let rooted = self.root_frame.slot(mir).is_some() || self.frame_or_static(ctx, mir);
            if (import.asynchronous || !rooted) && repr(ctx, mir.get_type(ctx))? == Repr::Ref {
                references.push(value.scalar()?);
            }
        }
        let mark = if references.is_empty() {
            self.root_mark(ctx)
        } else {
            self.publish_roots(ctx, &references)?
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
        let single_move =
            single_resource == Some(true) && effects.tracked.contains(Handles::RESOURCE);
        let mut tracked = effects.tracked;
        if single_borrow || single_move {
            tracked.remove(Handles::RESOURCE);
        }
        self.begin_boundary(ctx, tracked, Some(mark))?;
        self.canonical_borrows = true;
        let mut args = Vec::new();
        let param_area = import.indirect_size.map(|size| {
            let bytes = self.i32_const(ctx, size as i32);
            self.alloc(ctx, bytes)
        });
        for (index, ((abi, mir), value)) in
            import.params.iter().zip(&operands).zip(&values).enumerate()
        {
            let target = match param_area {
                Some(area) => Canonical::Memory(area, abi.offset),
                None => Canonical::Flat(&mut args),
            };
            if let AbiKind::Future { payload, anchor } = &abi.ty.kind
                && call.carries_fulfilled(ctx, index)
            {
                let handle = self.lower_fulfilled_future(ctx, payload, anchor, *mir, *value);
                let mut target = target;
                target.write(self, ctx, MemKind::I32, 0, handle);
            } else {
                self.lower_abi(
                    ctx,
                    &abi.ty,
                    BoundaryValue::Native(mir.get_type(ctx), *value),
                    target,
                )?;
            }
            if index == 0 && single_move {
                self.boundary_tx.moved_owner = Some(value.scalar()?);
            }
        }
        if let Some(area) = param_area {
            args.push(area);
        }
        let area = if let Some(result) = &import.result
            && signature.retptr
        {
            let size = self.i32_const(ctx, result.size as i32);
            let area = self.alloc(ctx, size);
            args.push(area);
            Some(area)
        } else {
            None
        };
        let transfer = if import.asynchronous {
            let owners = self.runtime(ctx, Runtime::RootsCapture, vec![mark]);
            let size = self.i32_const(ctx, transfer::SIZE as i32);
            let shape = self
                .state
                .data
                .pointer_shape(&[transfer::AREA, transfer::OWNERS]);
            let shape = self.i32_const(ctx, shape as i32);
            let transfer = self.runtime(ctx, Runtime::GcAlloc, vec![size, shape]);
            let index = self
                .state
                .foreign_transfers
                .iter()
                .position(|import| import.binding == binding)
                .unwrap_or_else(|| self.state.foreign_transfers.push_back(import));
            let kind = self.i32_const(ctx, index as i32);
            let area = area.unwrap_or_else(|| self.i32_const(ctx, 0));
            self.store(ctx, MemKind::I32, transfer, transfer::AREA, area);
            self.store(ctx, MemKind::I32, transfer, transfer::OWNERS, owners);
            self.store(ctx, MemKind::I32, transfer, transfer::KIND, kind);
            let scope = self
                .boundary_tx
                .scope
                .unwrap_or_else(|| self.i32_const(ctx, 0));
            self.store(ctx, MemKind::I32, transfer, transfer::SCOPE, scope);
            self.publish_root(ctx, transfer);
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
        self.commit_resources(ctx);
        if let Some(transfer) = transfer {
            // An async lowering returns its subtask status.
            let status = self.preserving_task(ctx, |b, ctx| {
                b.host(ctx, ValueHost::Foreign(foreign, WasmType::I32), args)
            });
            self.canonical_borrows = false;
            self.boundary_tx = crate::function::BoundaryRollback::default();
            let ty = perry_mir::TransferType::get(ctx).into();
            let promise = self.new_promise(ctx, ty)?;
            let mask = self.i32_const(ctx, 15);
            let state = self.num(ctx, NumOpcode::I32And, vec![status, mask]);
            let two = self.i32_const(ctx, 2);
            let returned = self.num(ctx, NumOpcode::I32Eq, vec![state, two]);
            let now = self.new_block(ctx, vec![]);
            let later = self.new_block(ctx, vec![]);
            let done = self.new_block(ctx, vec![]);
            let bits = self.slot_bits(ctx, transfer);
            self.cond_br(ctx, returned, (now, vec![]), (later, vec![]));
            self.block = now;
            self.runtime_void(ctx, Runtime::PromiseResolve, vec![promise, bits]);
            self.br(ctx, done, vec![]);
            self.block = later;
            let four = self.i32_const(ctx, 4);
            let handle = self.num(ctx, NumOpcode::I32ShrU, vec![status, four]);
            self.runtime_void(ctx, Runtime::ForeignRegister, vec![handle, promise, bits]);
            self.runtime_void(ctx, Runtime::TaskJoin, vec![handle]);
            self.br(ctx, done, vec![]);
            self.block = done;
            self.define(ctx, op, promise);
        } else {
            // A synchronous lowering returns one flat result directly; none, or more through
            // `area`.
            let result = self.preserving_task(ctx, |b, ctx| match signature.results.as_slice() {
                &[flat] => Some(b.host(ctx, ValueHost::Foreign(foreign, flat), args)),
                _ => {
                    b.host_void(ctx, EffectHost::Foreign(foreign), args);
                    None
                }
            });
            self.canonical_borrows = false;
            if let Some(abi) = &import.result {
                let mut slots = result.as_slice();
                let source = match area {
                    Some(area) => Canonical::Memory(area, 0),
                    None => Canonical::Flat(&mut slots),
                };
                self.lift_foreign_result(ctx, op, abi, source)?;
            }
        }
        if single_borrow {
            let owner = values[0].scalar()?;
            self.runtime_void(ctx, Runtime::ResourceBorrowLeave, vec![owner]);
        }
        self.finish_resources(ctx);
        self.reset_roots(ctx, mark);
        Ok(())
    }
    fn lift_foreign_result(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        abi: &AbiType,
        source: Canonical<&mut &[Value]>,
    ) -> Result<()> {
        let result = op.deref(ctx).get_result(0);
        let ty = result.get_type(ctx);
        let value = if result.num_uses(ctx) == 0 && !abi.has_handles() {
            self.discard_canonical_value(ctx, abi, source)?;
            self.zero(ctx, wasm_type(ctx, ty)?)
        } else if let Canonical::Memory(area, offset) = source
            && let AbiKind::Sum(sum @ SumLayout::Variant(..)) = &abi.kind
            && !abi.has_handles()
            && result.uses(ctx).iter().all(|use_| {
                Operation::get_op::<perry_mir::VariantTagOp>(use_.user_op(), ctx).is_some()
            })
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
            self.discard_canonical(ctx, abi, area, offset)?;
            let tag = self.load(ctx, sum.discriminant()?, area, offset);
            self.tag_slot(ctx, sum, tag)
        } else {
            self.lift_abi(ctx, abi, ty, source)?
        };
        self.define(ctx, op, value);
        Ok(())
    }

    fn finish_transfer_scope(&mut self, ctx: &mut Context, transfer: Value) {
        let scope = self.load(ctx, MemKind::I32, transfer, transfer::SCOPE);
        let done = self.enter_if(ctx, scope);
        self.runtime_void(ctx, Runtime::ResourceScopeFinish, vec![scope]);
        let zero = self.i32_const(ctx, 0);
        self.store(ctx, MemKind::I32, transfer, transfer::SCOPE, zero);
        self.drain_resources(ctx);
        self.br(ctx, done, vec![]);
        self.block = done;
    }
    pub(crate) fn foreign_finish(
        &mut self,
        ctx: &mut Context,
        op: Ptr<Operation>,
        binding: &str,
    ) -> Result<()> {
        let import = self.state.bindings.get(binding).copied().ok_or_else(|| {
            diag!(
                codes::CONTRACT_MISMATCH,
                "WIT import {binding} is absent from the selected world"
            )
        })?;
        let transfer = self.operand(ctx, op, 0)?;
        let mir = op.deref(ctx).get_result(0).get_type(ctx);
        if let Some(abi) = &import.result {
            let area = self.load(ctx, MemKind::I32, transfer, transfer::AREA);
            self.lift_foreign_result(ctx, op, abi, Canonical::Memory(area, 0))?;
        } else {
            let value = self.undefined(ctx, mir)?;
            self.define(ctx, op, value);
        }
        let zero = self.i32_const(ctx, 0);
        self.store(ctx, MemKind::I32, transfer, transfer::AREA, zero);
        self.store(ctx, MemKind::I32, transfer, transfer::OWNERS, zero);
        self.finish_transfer_scope(ctx, transfer);
        Ok(())
    }

    /// Release canonical result payload buffers before detaching the transfer when acknowledged
    /// cancellation races a returned result.
    pub(super) fn cleanup_foreign(&mut self, ctx: &mut Context) -> Result<()> {
        if self.state.foreign_transfers.is_empty() {
            return Ok(());
        }
        let next = self.new_block(ctx, vec![]);
        let dispose = self.new_block(ctx, vec![]);
        let done = self.new_block(ctx, vec![]);
        self.br(ctx, next, vec![]);
        self.block = next;
        let transfer = self.runtime(ctx, Runtime::ForeignCancelled, vec![]);
        self.cond_br(ctx, transfer, (dispose, vec![]), (done, vec![]));
        self.block = dispose;
        let returned = self.load(ctx, MemKind::I32, transfer, transfer::RETURNED);
        let clear = self.enter_if(ctx, returned);
        let kind = self.load(ctx, MemKind::I32, transfer, transfer::KIND);
        let area = self.load(ctx, MemKind::I32, transfer, transfer::AREA);
        for index in 0..self.state.foreign_transfers.len() {
            let import = self.state.foreign_transfers[index];
            let index = self.i32_const(ctx, index as i32);
            let matches = self.num(ctx, NumOpcode::I32Eq, vec![kind, index]);
            let other = self.enter_if(ctx, matches);
            if let Some(abi) = &import.result {
                self.discard_canonical(ctx, abi, area, 0)?;
            }
            self.br(ctx, clear, vec![]);
            self.block = other;
        }
        self.trap(ctx);
        self.block = clear;
        self.finish_transfer_scope(ctx, transfer);
        let zero = self.i32_const(ctx, 0);
        self.store(ctx, MemKind::I32, transfer, transfer::AREA, zero);
        self.store(ctx, MemKind::I32, transfer, transfer::OWNERS, zero);
        self.br(ctx, next, vec![]);
        self.block = done;
        Ok(())
    }

    pub(super) fn discard_canonical(
        &mut self,
        ctx: &mut Context,
        abi: &AbiType,
        area: Value,
        offset: u32,
    ) -> Result<()> {
        self.discard_canonical_value(ctx, abi, Canonical::Memory(area, offset))
    }

    pub(super) fn discard_canonical_value(
        &mut self,
        ctx: &mut Context,
        abi: &AbiType,
        source: Canonical<&mut &[Value]>,
    ) -> Result<()> {
        let collectible = self.state.collectible;
        if !abi.needs_discard(collectible) {
            if let Canonical::Flat(values) = source {
                let n = abi.direct()?.len();
                values
                    .split_off(..n)
                    .ok_or_else(|| internal!("too few flat values"))?;
            }
            return Ok(());
        }
        if let AbiKind::Sum(sum) = &abi.kind
            && let Some(call) = self.shared_sum_read(ctx, abi, sum, &source, SumRead::Discard)?
        {
            self.insert(ctx, call.get_operation());
            return Ok(());
        }
        self.discard_inline(ctx, abi, source)
    }

    pub(super) fn discard_inline(
        &mut self,
        ctx: &mut Context,
        abi: &AbiType,
        mut source: Canonical<&mut &[Value]>,
    ) -> Result<()> {
        let collectible = self.state.collectible;
        match &abi.kind {
            AbiKind::String | AbiKind::List(_) => {
                let data = source.read(self, ctx, MemKind::I32, 0)?;
                match (&abi.kind, &mut source) {
                    (AbiKind::List(element), _) if element.needs_discard(collectible) => {
                        let len = source.read(self, ctx, MemKind::I32, 4)?;
                        self.list_elements(ctx, element, data, len, |b, ctx, _, element_area| {
                            b.discard_canonical(ctx, element, element_area, 0)
                        })?;
                    }
                    (_, Canonical::Flat(_)) => {
                        let _ = source.read(self, ctx, MemKind::I32, 4)?;
                    }
                    _ => {}
                }
                if collectible {
                    self.runtime_void(ctx, Runtime::CabiRelease, vec![data]);
                }
            }
            AbiKind::Record(record) => {
                for (_, field) in &record.fields {
                    self.discard_canonical_value(ctx, &field.ty, source.at(field.offset))?;
                }
            }
            AbiKind::Sum(sum) => {
                let tag = source.read(self, ctx, sum.discriminant()?, 0)?;
                let flat = match &mut source {
                    Canonical::Flat(values) => {
                        let layout = abi.payload_slots()?;
                        let values = values
                            .split_off(..layout.len())
                            .ok_or_else(|| internal!("too few joined flat values"))?;
                        Some(values)
                    }
                    Canonical::Memory(..) => None,
                };
                let mut slots = Vec::new();
                let done = self.new_block(ctx, vec![]);
                for (case, (_, payload)) in sum.cases().enumerate() {
                    let Some(payload) = payload else {
                        continue;
                    };
                    if !payload.ty.needs_discard(collectible) {
                        continue;
                    }
                    let expected = self.i32_const(ctx, case as i32);
                    let matches = self.num(ctx, NumOpcode::I32Eq, vec![tag, expected]);
                    let next = self.enter_if(ctx, matches);
                    match flat {
                        Some(values) => {
                            let layout = payload.ty.direct()?;
                            slots.clear();
                            slots.extend_from_slice(
                                values
                                    .get(..layout.len())
                                    .ok_or_else(|| internal!("too few joined flat values"))?,
                            );
                            self.coerce_slots(ctx, &mut slots, layout)?;
                            self.discard_canonical_value(
                                ctx,
                                &payload.ty,
                                Canonical::Flat(&mut slots.as_slice()),
                            )?;
                        }
                        None => {
                            self.discard_canonical_value(
                                ctx,
                                &payload.ty,
                                source.at(payload.offset),
                            )?;
                        }
                    }
                    self.br(ctx, done, vec![]);
                    self.block = next;
                }
                self.br(ctx, done, vec![]);
                self.block = done;
            }
            AbiKind::Resource { key, owned: true } => {
                let handle = source.read(self, ctx, MemKind::I32, 0)?;
                self.discard_resource(ctx, *key, handle);
            }
            AbiKind::ByteStream => {
                let handle = source.read(self, ctx, MemKind::I32, 0)?;
                self.runtime_void(ctx, Runtime::WebReadableDrop, vec![handle]);
            }
            AbiKind::Future { anchor, .. } => {
                let handle = source.read(self, ctx, MemKind::I32, 0)?;
                let drop = EffectHost::Foreign(anchor.drop_readable_builtin());
                self.preserving_task(ctx, |b, ctx| b.host_void(ctx, drop, vec![handle]));
            }
            _ => {}
        }
        Ok(())
    }
}
