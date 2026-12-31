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
            let receiver = self.defined_operand(object)?;
            let (this, rest) = params
                .split_first()
                .ok_or_else(|| internal!("WIT resource method has no receiver"))?;
            let ty = self.shapes.wit_carrier(*this, WitView::Input)?;
            values.push(self.fit(receiver, ty)?);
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
                self.shapes.resource_result_type(self.ctx, result)?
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
                    perry_mir::integer_type(self.ctx, integer),
                    APInt::from_u64(n as u64, bw(64)),
                );
                let constant = self
                    .mir
                    .emit_value(ConstantOp::new(self.ctx, Box::new(literal)), self.ctx);
                self.bigint_view(constant)
            } else if resource_method
                && matches!(arg, Expr::Undefined)
                && absence(self.ctx, host)
                    .is_some_and(|states| states.admits(perry_mir::Absent::Null))
            {
                self.absent_literal(Absent::Null, Some(host))?
            } else {
                self.expression(arg)?
            };
            let actual = value.get_type(self.ctx);
            let value = if perry_mir::accepts_import_input(self.ctx, actual, host) {
                value
            } else if optional_value(self.ctx, host).is_none()
                && optional_value(self.ctx, actual)
                    .is_some_and(|inner| perry_mir::accepts_import_input(self.ctx, inner, host))
            {
                self.defined(value)?
            } else if optional_value(self.ctx, actual).is_none()
                && let Some((inner, states)) = optional_parts(self.ctx, host)
                && perry_mir::accepts_import_input(self.ctx, actual, inner)
            {
                let wrapped = perry_mir::OptionalType::get_with(self.ctx, actual, states).into();
                self.mir
                    .emit_value(WrapOp::with_type(self.ctx, value, wrapped), self.ctx)
            } else {
                self.boundary_fit(value, host, Side::Host)?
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
                    .unwrap_or_else(|| void_type(self.ctx));
                let params = values.iter().map(|v| v.get_type(self.ctx)).collect();
                let (wrapper, payload) = wrapper(
                    self.ctx,
                    self.wrappers,
                    self.definitions,
                    binding,
                    params,
                    finished,
                )?;
                let op = AsyncCallOp::new(self.ctx, wrapper, values, payload);
                let promise = self.mir.emit_value(op, self.ctx);
                return self.received(Some(promise), guest);
            }
            ImportResult::Throws(result) => {
                Some(self.shapes.resource_result_type(self.ctx, result)?)
            }
            ImportResult::Resource(action, value) => {
                let [input] = values.as_slice() else {
                    bail_internal!("resource operation requires a single argument")
                };
                let result = value.map(boundary).transpose()?;
                let op = self
                    .mir
                    .emit(ResourceOp::new(self.ctx, action, *input, result), self.ctx);
                let raw = op.get_operation().deref(self.ctx).results().next();
                return self.received(raw, guest);
            }
            ImportResult::Value(value) => value.map(boundary).transpose()?,
        };
        let op = perry_mir::ForeignOp::new(
            self.ctx,
            perry_mir::Phase::Call,
            binding,
            values,
            result.into_iter().collect(),
        );
        let op = self.mir.emit(op, self.ctx);
        let raw = op.get_operation().deref(self.ctx).results().next();
        match (outcome, raw) {
            (ImportResult::Throws(result), Some(value)) => {
                self.resource_result(value, result, guest)
            }
            (ImportResult::Value(_), raw) => self.received(raw, guest),
            _ => Ok(raw),
        }
    }

    fn received(&mut self, raw: Option<Value>, guest: Option<TypeHandle>) -> Result<Option<Value>> {
        let (Some(raw), Some(guest)) = (raw, guest) else {
            return Ok(raw);
        };
        self.boundary_fit(raw, guest, Side::Guest).map(Some)
    }

    fn resource_result(
        &mut self,
        raw: Value,
        result: WitResult<'_>,
        guest: Option<TypeHandle>,
    ) -> Result<Option<Value>> {
        let tag = self
            .mir
            .emit_value(perry_mir::VariantTagOp::new(self.ctx, raw), self.ctx);
        let err_tag = self.mir.string(self.ctx, "err");
        let failed = self.mir.compare(self.ctx, CompareKind::Eq, tag, err_tag);
        let success = self.mir.enter_case(self.ctx, failed);
        let payload = |b: &mut Self, wit| -> Result<Value> {
            let carrier = b.shapes.wit_carrier(wit, WitView::Boundary)?;
            Ok(b.mir
                .emit_value(perry_mir::VariantPayloadOp::new(b.ctx, raw, carrier), b.ctx))
        };
        if let Some(wit) = result.err {
            let error = payload(self, wit)?;
            let error = if let Some(wit_parser::TypeDefKind::Variant(variant)) =
                perry_contract::type_kind(wit.resolve, wit.ty)
            {
                let tag = self
                    .mir
                    .emit_value(perry_mir::VariantTagOp::new(self.ctx, error), self.ctx);
                for case in &variant.cases {
                    let Some(owner) = case
                        .ty
                        .and_then(|ty| crate::wit::owned_resource(wit.resolve, ty))
                    else {
                        continue;
                    };
                    let expected = self.mir.string(self.ctx, &case.name);
                    let matches = self.mir.compare(self.ctx, CompareKind::Eq, tag, expected);
                    let next = self.mir.enter_case(self.ctx, matches);
                    let resource =
                        perry_mir::ResourceType::get(self.ctx, owner.index() as u32).into();
                    let handle = self.mir.emit_value(
                        perry_mir::VariantPayloadOp::new(self.ctx, error, resource),
                        self.ctx,
                    );
                    self.mir.emit(
                        ResourceOp::new(self.ctx, ResourceAction::Drop, handle, None),
                        self.ctx,
                    );
                    self.mir.jump(self.ctx, next);
                    self.mir.switch_to(next);
                }
                self.mir
                    .emit_value(ErrorNewOp::new(self.ctx, ErrorKind::Any, tag), self.ctx)
            } else {
                error
            };
            let reason = self.rejection_reason(error, None)?;
            self.raise_reason(reason);
        } else {
            self.raise_error(ErrorKind::Any, "");
        }
        self.mir.switch_to(success);
        let value = result.ok.map(|ty| payload(self, ty)).transpose()?;
        self.received(value, guest)
    }
}
