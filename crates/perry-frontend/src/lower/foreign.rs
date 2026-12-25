//! Imported async functions specialize only their canonical input views.
use super::*;
use crate::engine::types::WitView;
use crate::wit::{ImportKind, ImportResult, WitResult};
use perry_mir::{ForeignOp, Phase, ResourceAction, ResourceOp};

/// `Number.MAX_SAFE_INTEGER`: 64-bit import arguments accept integer literals up to this magnitude.
const MAX_SAFE_INTEGER: u64 = (1 << 53) - 1;

fn wrapper<'h>(
    ctx: &mut Context,
    shapes: &mut Shapes<'h>,
    binding: &'h str,
    params: Vec<TypeHandle>,
    result: TypeHandle,
) -> Result<(Identifier, TypeHandle)> {
    let (returned, assimilate) = match perry_mir::typed::<PromiseType>(ctx, result) {
        Some(promise) => (promise.deref(ctx).value(), true),
        None => (result, false),
    };
    let key = (binding, params.clone());
    if let Some(name) = shapes.foreign_wrappers.get(&key) {
        return Ok((name.clone(), returned));
    }
    let mut index = shapes.foreign_wrappers.len();
    let name = loop {
        let name = format!("perry_host_wrapper_{index}");
        if !shapes.has_function(&name)
            && shapes
                .foreign_wrappers
                .values()
                .all(|other| other.as_ref() != name)
        {
            break identifier(&name)?;
        }
        index += 1;
    };
    let ty = FunctionType::get(ctx, params, vec![returned]);
    let function = FuncOp::new(ctx, name.clone(), ty);
    set_async(ctx, &function);
    let block = function.get_entry_block(ctx);
    let mut inserter = IRInserter::<DummyListener>::new_at_block_end(block);
    let args = block.deref(ctx).arguments().collect();
    let transfer = perry_mir::TransferType::get(ctx).into();
    let promise = PromiseType::get(ctx, transfer).into();
    let start = ForeignOp::new(ctx, Phase::Start, binding, args, vec![promise]);
    inserter.append_op(ctx, &start);
    let pending = start.get_operation().deref(ctx).get_result(0);
    let await_op = AwaitOp::new(ctx, pending).to_diag(ctx)?;
    inserter.append_op(ctx, &await_op);
    let finish = ForeignOp::new(
        ctx,
        Phase::Finish,
        binding,
        vec![await_op.get_result(ctx)],
        vec![result],
    );
    inserter.append_op(ctx, &finish);
    let mut value = finish.get_operation().deref(ctx).get_result(0);
    if assimilate {
        let awaited = AwaitOp::new(ctx, value).to_diag(ctx)?;
        inserter.append_op(ctx, &awaited);
        value = awaited.get_result(ctx);
    }
    let ret = ReturnOp::new(ctx, vec![value]);
    inserter.append_op(ctx, &ret);
    shapes
        .module
        .append_operation(ctx, function.get_operation(), 0);
    shapes.foreign_wrappers.insert(key, name.clone());
    Ok((name, returned))
}

impl Shapes<'_> {
    fn wit_carrier(&self, value: crate::wit::WitValue<'_>, view: WitView) -> Result<TypeHandle> {
        Ok(self
            .resolved_binding(self.types.source.boundary_type(value, view)?)?
            .carrier)
    }

    fn resource_result_type(
        &self,
        ctx: &Context,
        result: WitResult<'_>,
        view: WitView,
    ) -> Result<TypeHandle> {
        let mut payload = |wit| self.wit_carrier(wit, view);
        Ok(perry_mir::VariantType::get(
            ctx,
            vec![
                ("ok".into(), result.ok.map(&mut payload).transpose()?),
                ("err".into(), result.err.map(payload).transpose()?),
            ],
        )
        .into())
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    pub(super) fn import_call(
        &mut self,
        ctx: &mut Context,
        member: crate::wit::MemberId,
        kind: ImportKind,
        expr: &'s Expr,
    ) -> Result<Option<Value>> {
        let args = hir_compat::call_arguments(expr)
            .ok_or_else(|| internal!("expected a WIT invocation"))?;
        let (binding, signature) = member.binding(self.shapes.decls.world)?;
        let mut params = signature
            .abi_params
            .as_deref()
            .ok_or_else(|| internal!("missing WIT resource binding {binding}"))?;
        let mut values = Vec::with_capacity(params.len());
        if kind == ImportKind::Method {
            let object = match expr {
                Expr::Call { callee, .. } => hir_compat::member(callee),
                _ => None,
            }
            .ok_or_else(|| internal!("missing WIT method receiver"))?
            .0;
            let receiver = self.defined_operand(ctx, object)?;
            let (this, rest) = params
                .split_first()
                .ok_or_else(|| internal!("WIT resource method has no receiver"))?;
            let ty = self.shapes.wit_carrier(*this, WitView::Argument)?;
            values.push(self.fit(ctx, receiver, ty)?);
            params = rest;
        }
        if args.len() != params.len() {
            bail_diag!(
                codes::CONTRACT_MISMATCH,
                "WIT import {binding} expects {} arguments, got {}",
                params.len(),
                args.len()
            );
        }
        let resource_method = kind != ImportKind::Function;
        for (arg, &wit) in args.iter().zip(params) {
            let [ty, host] = if resource_method && let Some(result) = wit.result() {
                [WitView::Boundary, WitView::Returned]
                    .map(|view| self.shapes.resource_result_type(ctx, result, view))
            } else {
                [WitView::Input, WitView::Argument].map(|view| self.shapes.wit_carrier(wit, view))
            };
            let (ty, host) = (ty?, host?);
            let value = if let &Expr::Integer(n) = arg
                && let Some(integer) = wit.integer().filter(|i| i.bits() == 64)
                && n.unsigned_abs() <= MAX_SAFE_INTEGER
                && (integer.signed() || n >= 0)
            {
                use pliron::utils::apint::{APInt, bw};
                let literal = IntegerAttr::new(
                    perry_mir::integer_type(ctx, integer),
                    APInt::from_u64(n as u64, bw(64)),
                );
                let constant = self.emit_value(ConstantOp::new(ctx, Box::new(literal)), ctx);
                self.bigint_view(ctx, constant)
            } else if resource_method
                && matches!(arg, Expr::Undefined)
                && absence(ctx, ty).is_some_and(|states| states.admits(perry_mir::Absent::Null))
            {
                self.absent_literal(ctx, Absent::Null, Some(ty))?
            } else {
                self.expression_with(ctx, arg, Some(ty))?
            };
            let actual = value.get_type(ctx);
            let value = if perry_mir::accepts_import_input(ctx, actual, host) {
                value
            } else if optional_value(ctx, host).is_none()
                && optional_value(ctx, actual)
                    .is_some_and(|inner| perry_mir::accepts_import_input(ctx, inner, host))
            {
                self.defined(ctx, value)?
            } else if optional_value(ctx, actual).is_none()
                && let Some((inner, states)) = optional_parts(ctx, host)
                && perry_mir::accepts_import_input(ctx, actual, inner)
            {
                let wrapped = perry_mir::OptionalType::get_with(ctx, actual, states).into();
                self.emit_value(WrapOp::with_type(ctx, value, wrapped), ctx)
            } else {
                self.boundary_fit(ctx, value, host)?
            };
            values.push(value);
        }
        let outcome = signature.outcome(kind);
        let boundary = |wit| self.shapes.wit_carrier(wit, WitView::Returned);
        let result = match outcome {
            ImportResult::Async(value) => {
                let finished = value
                    .map(boundary)
                    .transpose()?
                    .unwrap_or_else(|| void_type(ctx));
                let params = values.iter().map(|v| v.get_type(ctx)).collect();
                let (wrapper, payload) = wrapper(ctx, self.shapes, binding, params, finished)?;
                let op = AsyncCallOp::new(ctx, wrapper, values, payload);
                let promise = self.emit_value(op, ctx);
                let Some(value) = value else {
                    return Ok(Some(promise));
                };
                let guest = self.shapes.wit_carrier(value, WitView::Boundary)?;
                let settled = perry_mir::typed::<PromiseType>(ctx, guest)
                    .map_or(guest, |promise| promise.deref(ctx).value());
                return self
                    .coerce_promise(ctx, promise, settled, Adoption::Import)
                    .map(Some);
            }
            ImportResult::Throws(result) => Some(self.shapes.resource_result_type(
                ctx,
                result,
                WitView::Returned,
            )?),
            ImportResult::Resource(action, value) => {
                let [input] = values.as_slice() else {
                    bail_internal!("resource operation requires a single argument")
                };
                let result = value.map(boundary).transpose()?;
                let op = self.emit(ResourceOp::new(ctx, action, *input, result), ctx);
                let raw = op.get_operation().deref(ctx).results().next();
                return self.received(ctx, raw, value);
            }
            ImportResult::Value(value) => value.map(boundary).transpose()?,
        };
        let op = perry_mir::ForeignOp::new(
            ctx,
            perry_mir::Phase::Call,
            binding,
            values,
            result.into_iter().collect(),
        );
        let op = self.emit(op, ctx);
        let raw = op.get_operation().deref(ctx).results().next();
        match (outcome, raw) {
            (ImportResult::Throws(result), Some(value)) => self.resource_result(ctx, value, result),
            (ImportResult::Value(value), raw) => self.received(ctx, raw, value),
            _ => Ok(raw),
        }
    }

    fn received(
        &mut self,
        ctx: &mut Context,
        raw: Option<Value>,
        wit: Option<crate::wit::WitValue<'_>>,
    ) -> Result<Option<Value>> {
        let (Some(raw), Some(wit)) = (raw, wit) else {
            return Ok(raw);
        };
        let guest = self.shapes.wit_carrier(wit, WitView::Boundary)?;
        self.boundary_fit(ctx, raw, guest).map(Some)
    }

    fn resource_result(
        &mut self,
        ctx: &mut Context,
        raw: Value,
        result: WitResult<'_>,
    ) -> Result<Option<Value>> {
        let tag = self.emit_value(perry_mir::VariantTagOp::new(ctx, raw), ctx);
        let err_tag = self.string(ctx, "err");
        let failed = self.compare(ctx, CompareKind::Eq, tag, err_tag);
        let success = self.enter_case(ctx, failed);
        let payload = |b: &mut Self, ctx: &mut Context, wit| -> Result<Value> {
            let carrier = b.shapes.wit_carrier(wit, WitView::Returned)?;
            let raw = b.emit_value(perry_mir::VariantPayloadOp::new(ctx, raw, carrier), ctx);
            let guest = b.shapes.wit_carrier(wit, WitView::Boundary)?;
            b.boundary_fit(ctx, raw, guest)
        };
        if let Some(wit) = result.err {
            let error = payload(self, ctx, wit)?;
            let error = if let Some(wit_parser::TypeDefKind::Variant(variant)) =
                perry_contract::type_kind(wit.resolve, wit.ty)
            {
                let tag = self.emit_value(perry_mir::VariantTagOp::new(ctx, error), ctx);
                for case in &variant.cases {
                    let Some(owner) = case
                        .ty
                        .and_then(|ty| crate::wit::owned_resource(wit.resolve, ty))
                    else {
                        continue;
                    };
                    let expected = self.string(ctx, &case.name);
                    let matches = self.compare(ctx, CompareKind::Eq, tag, expected);
                    let next = self.enter_case(ctx, matches);
                    let resource = perry_mir::ResourceType::get(ctx, owner.index() as u32).into();
                    let handle = self
                        .emit_value(perry_mir::VariantPayloadOp::new(ctx, error, resource), ctx);
                    self.emit(
                        ResourceOp::new(ctx, ResourceAction::Drop, handle, None),
                        ctx,
                    );
                    self.jump(ctx, next);
                    self.switch_to(next);
                }
                self.emit_value(ErrorNewOp::new(ctx, ErrorKind::Any, tag), ctx)
            } else {
                error
            };
            let reason = self.rejection_reason(ctx, error, None)?;
            self.raise_reason(ctx, reason);
        } else {
            self.raise_error(ctx, ErrorKind::Any, "");
        }
        self.switch_to(success);
        result.ok.map(|ty| payload(self, ctx, ty)).transpose()
    }
}
