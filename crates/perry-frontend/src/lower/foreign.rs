//! Imported async functions specialize only their canonical input views.
use super::*;
use crate::engine::types::WitView;
use crate::wit::{ImportKind, ImportResult, WitResult};
use perry_mir::{ForeignOp, Phase, ResourceAction, ResourceOp};

/// `Number.MAX_SAFE_INTEGER`: 64-bit import arguments accept integer literals up to this magnitude.
const MAX_SAFE_INTEGER: u64 = (1 << 53) - 1;

fn wrapper<'h>(
    ctx: &mut Context,
    wrappers: &mut Wrappers<'h>,
    functions: &Definitions<'_>,
    binding: &'h str,
    params: Vec<TypeHandle>,
    result: TypeHandle,
) -> Result<(Identifier, TypeHandle)> {
    let (returned, assimilate) = match perry_mir::typed::<PromiseType>(ctx, result) {
        Some(promise) => (promise.deref(ctx).value(), true),
        None => (result, false),
    };
    let ty = FunctionType::get(ctx, params, vec![returned]);
    let name = match wrappers.reserve(
        functions,
        Wrapper::Host {
            binding,
            signature: ty,
            result,
        },
    )? {
        Definition::Reuse(name) => return Ok((name, returned)),
        Definition::Emit(name) => name,
    };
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
    wrappers.define(ctx, function);
    Ok((name, returned))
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
            let ty = self.shapes.wit_carrier(*this, WitView::Input)?;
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
            let host = if resource_method && let Some(result) = wit.result() {
                self.shapes.resource_result_type(ctx, result)?
            } else {
                self.shapes.wit_carrier(wit, WitView::Input)?
            };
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
                let constant = self
                    .mir
                    .emit_value(ConstantOp::new(ctx, Box::new(literal)), ctx);
                self.bigint_view(ctx, constant)
            } else if resource_method
                && matches!(arg, Expr::Undefined)
                && absence(ctx, host).is_some_and(|states| states.admits(perry_mir::Absent::Null))
            {
                self.absent_literal(ctx, Absent::Null, Some(host))?
            } else {
                self.expression(ctx, arg)?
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
                self.mir
                    .emit_value(WrapOp::with_type(ctx, value, wrapped), ctx)
            } else {
                self.boundary_fit(ctx, value, host, Side::Host)?
            };
            values.push(value);
        }
        let outcome = signature.outcome(kind);
        let guest = (self.site(expr)?.object)
            .map(|ty| self.shapes.resolved_binding(ty))
            .transpose()?
            .map(|binding| binding.carrier);
        let boundary = |wit| self.shapes.wit_carrier(wit, WitView::Boundary);
        let result = match outcome {
            ImportResult::Async(value) => {
                let finished = value
                    .map(boundary)
                    .transpose()?
                    .unwrap_or_else(|| void_type(ctx));
                let params = values.iter().map(|v| v.get_type(ctx)).collect();
                let (wrapper, payload) = wrapper(
                    ctx,
                    self.wrappers,
                    self.definitions,
                    binding,
                    params,
                    finished,
                )?;
                let op = AsyncCallOp::new(ctx, wrapper, values, payload);
                let promise = self.mir.emit_value(op, ctx);
                return self.received(ctx, Some(promise), guest);
            }
            ImportResult::Throws(result) => Some(self.shapes.resource_result_type(ctx, result)?),
            ImportResult::Resource(action, value) => {
                let [input] = values.as_slice() else {
                    bail_internal!("resource operation requires a single argument")
                };
                let result = value.map(boundary).transpose()?;
                let op = self
                    .mir
                    .emit(ResourceOp::new(ctx, action, *input, result), ctx);
                let raw = op.get_operation().deref(ctx).results().next();
                return self.received(ctx, raw, guest);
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
        let op = self.mir.emit(op, ctx);
        let raw = op.get_operation().deref(ctx).results().next();
        match (outcome, raw) {
            (ImportResult::Throws(result), Some(value)) => {
                self.resource_result(ctx, value, result, guest)
            }
            (ImportResult::Value(_), raw) => self.received(ctx, raw, guest),
            _ => Ok(raw),
        }
    }

    fn received(
        &mut self,
        ctx: &mut Context,
        raw: Option<Value>,
        guest: Option<TypeHandle>,
    ) -> Result<Option<Value>> {
        let (Some(raw), Some(guest)) = (raw, guest) else {
            return Ok(raw);
        };
        self.boundary_fit(ctx, raw, guest, Side::Guest).map(Some)
    }

    fn resource_result(
        &mut self,
        ctx: &mut Context,
        raw: Value,
        result: WitResult<'_>,
        guest: Option<TypeHandle>,
    ) -> Result<Option<Value>> {
        let tag = self
            .mir
            .emit_value(perry_mir::VariantTagOp::new(ctx, raw), ctx);
        let err_tag = self.mir.string(ctx, "err");
        let failed = self.mir.compare(ctx, CompareKind::Eq, tag, err_tag);
        let success = self.mir.enter_case(ctx, failed);
        let payload = |b: &mut Self, ctx: &mut Context, wit| -> Result<Value> {
            let carrier = b.shapes.wit_carrier(wit, WitView::Boundary)?;
            Ok(b.mir
                .emit_value(perry_mir::VariantPayloadOp::new(ctx, raw, carrier), ctx))
        };
        if let Some(wit) = result.err {
            let error = payload(self, ctx, wit)?;
            let error = if let Some(wit_parser::TypeDefKind::Variant(variant)) =
                perry_contract::type_kind(wit.resolve, wit.ty)
            {
                let tag = self
                    .mir
                    .emit_value(perry_mir::VariantTagOp::new(ctx, error), ctx);
                for case in &variant.cases {
                    let Some(owner) = case
                        .ty
                        .and_then(|ty| crate::wit::owned_resource(wit.resolve, ty))
                    else {
                        continue;
                    };
                    let expected = self.mir.string(ctx, &case.name);
                    let matches = self.mir.compare(ctx, CompareKind::Eq, tag, expected);
                    let next = self.mir.enter_case(ctx, matches);
                    let resource = perry_mir::ResourceType::get(ctx, owner.index() as u32).into();
                    let handle = self
                        .mir
                        .emit_value(perry_mir::VariantPayloadOp::new(ctx, error, resource), ctx);
                    self.mir.emit(
                        ResourceOp::new(ctx, ResourceAction::Drop, handle, None),
                        ctx,
                    );
                    self.mir.jump(ctx, next);
                    self.mir.switch_to(next);
                }
                self.mir
                    .emit_value(ErrorNewOp::new(ctx, ErrorKind::Any, tag), ctx)
            } else {
                error
            };
            let reason = self.rejection_reason(ctx, error, None)?;
            self.raise_reason(ctx, reason);
        } else {
            self.raise_error(ctx, ErrorKind::Any, "");
        }
        self.mir.switch_to(success);
        let value = result.ok.map(|ty| payload(self, ctx, ty)).transpose()?;
        self.received(ctx, value, guest)
    }
}
