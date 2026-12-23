//! Select typed call targets for finite sets of functions.
use super::calls::CallOrigin;
use super::*;
use crate::engine::boundary::TemplateView;

impl TemplateView<'_> {
    fn variadic(&self) -> bool {
        self.arguments.is_some() || self.source_params().any(|p| p.is_rest)
    }

    pub(super) fn accepted_inputs<'i, T>(&self, inputs: &'i [T]) -> &'i [T] {
        if self.variadic() {
            inputs
        } else {
            &inputs[..inputs.len().min(self.fixed_params())]
        }
    }

    pub(super) fn fixed_params(&self) -> usize {
        if matches!(self.kind, TemplateKind::Settler { .. }) {
            return self.input_arity();
        }
        self.source_params()
            .take_while(|param| !param.is_rest)
            .count()
    }
}

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_stringify(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        input: &'h Expr,
    ) -> Result<Ty> {
        let value = self.eval_operand(s, input, None)?;
        self.read_dynamic(s.inst, input, value.ty);
        let [replacer, space] = hir_compat::stringify_options(expr);
        let list = if let Some(arg) = replacer {
            let item = self.eval_operand(s, arg, None)?;
            self.record_coercion(s.inst, arg, item.ty, Ty::DYNAMIC);
            if !self.types.has_func(item.ty)
                && !matches!(arg, Expr::Closure { .. } | Expr::FuncRef(_))
            {
                let names = builtins::iterated_element(self.ctx, self.decls, self.types, item.ty)
                    .unwrap_or(Ty::DYNAMIC);
                self.read_listed_keys(s.inst, names);
            }
            item
        } else {
            Value::scalar(Ty::VOID)
        };
        let gap = if let Some(arg) = space {
            let item = self.eval_operand(s, arg, None)?;
            self.record_coercion(s.inst, arg, item.ty, Ty::DYNAMIC);
            item
        } else {
            Value::scalar(Ty::VOID)
        };
        if !self.runs_natively(s.inst)
            && ![value.ty, list.ty, gap.ty].contains(&Ty::BOTTOM)
            && (list.ty != Ty::VOID
                || gap.ty != Ty::VOID
                || self.operand_may_call(s.inst, input, value.ty, true))
        {
            self.record_runtime_call(
                s.inst,
                Runtime::Stringify,
                &[Value::dynamic(value.origin), list, gap],
            )?;
        }
        let silent = replacer.is_some()
            || self.types.has_func(value.ty)
            || self
                .types
                .alternatives(&value.ty)
                .iter()
                .any(|&ty| matches!(ty, Ty::DYNAMIC | Ty::VOID | Ty::SYMBOL));
        Ok(if silent {
            self.types.with_absences(Ty::STRING, Absence::Undefined)
        } else {
            Ty::STRING
        })
    }

    pub(super) fn select_call_arm(
        &mut self,
        s: &mut EvalState,
        identity: FuncIdentity,
        recv_ty: Option<Ty>,
        arg_tys: &[Ty],
        invocation: CallOrigin<'h>,
    ) -> Result<(DispatchArm, Ty)> {
        let byte_offset = invocation.offset();
        let (source, type_args, spread) = match invocation {
            CallOrigin::Source(call, spread) => (Some(call), call.type_args, spread),
            CallOrigin::Callback(_, type_args) => (None, type_args, None),
        };
        let args = source.and_then(|call| call.args.plain());
        let view = self.index.view(identity.template);
        if let Some(site) = view.kind.resolve_site()
            && let Some(&ty) = arg_tys.first()
            && let Some(value) = args.and_then(|args| args.first())
            && !self.types.is_promise_ty(ty)
        {
            let loc = SiteEntry::promise(&self.inst_sites, identity.capture_owner, site)?;
            let target = self.facts.read_storage(s.inst, loc).1;
            self.record_coercion(s.inst, value, ty, target);
        }
        if recv_ty.is_none()
            && args.into_iter().flatten().any(|a| {
                matches!(
                    a,
                    Expr::Closure {
                        captures_new_target: true,
                        ..
                    }
                )
            })
        {
            return Err(self.hir.locations.annotate_call(
                Diagnostic::unsupported(
                    "a callback that captures new.target requires its original receiver",
                ),
                byte_offset,
            ));
        }
        let recv = recv_ty
            .filter(|_| view.takes_receiver())
            .map(Receiver::Object);
        let (parameters, given) = if source.is_some() {
            self.call_parameters(s.inst, view, (arg_tys, spread))
        } else {
            (arg_tys.into(), Some(arg_tys.len()))
        };
        let call_args = if source.is_some() && !view.kind.is_class_member() {
            parameters.as_ref()
        } else {
            view.accepted_inputs(&parameters)
        };
        let type_args = self.eval_type_args(s.inst, type_args);
        let ranges: Vec<_> = args
            .filter(|args| args.len() == arg_tys.len())
            .into_iter()
            .flatten()
            .map(|arg| self.operand(arg).range)
            .collect();
        let (target, ret) = self.request_call(
            InstanceReq::new(identity.template, call_args, Some(s.inst))
                .given(given)
                .receiver(recv)
                .owner(identity.capture_owner)
                .type_args(&type_args)
                .ranges(&ranges)
                .at(byte_offset),
        )?;
        let supplied = given.map_or(parameters.as_ref(), |_| arg_tys);
        self.check_callback_params(s.inst, target, supplied, byte_offset)?;
        Ok((
            DispatchArm {
                link: ArmLink::End,
                identity,
                target,
                receiver: recv.is_some(),
            },
            ret,
        ))
    }

    pub(super) fn callback_dispatcher(
        &mut self,
        s: &mut EvalState,
        callee_ty: Ty,
        identities: &[FuncIdentity],
        inputs: &[Ty],
        receiver: Option<Ty>,
        origin: CallOrigin<'h>,
    ) -> Result<(DispatcherId, bool, Ty)> {
        // The dispatcher passes positional arguments: after an array spread, each position up
        // to the widest arm takes one of its elements or `undefined`. When an arm takes rest
        // parameters or reads `arguments`, the dispatcher instead passes the spread as one array
        // and each arm binds it as the source call would.
        let expanded;
        let mut spread = None;
        let inputs = match origin {
            CallOrigin::Source(_, Some(at)) => {
                let views = identities.iter().map(|id| self.index.view(id.template));
                if views.clone().any(TemplateView::variadic) {
                    spread = Some(at);
                    inputs
                } else {
                    let widest = views.map(TemplateView::fixed_params).max().unwrap_or(0);
                    expanded = self.spread_inputs(inputs, at, widest);
                    expanded.as_slice()
                }
            }
            _ => inputs,
        };
        let origin = match origin {
            CallOrigin::Source(call, _) if spread.is_none() => {
                CallOrigin::Callback(call.offset, call.type_args)
            }
            origin => origin,
        };
        let mut result = Ty::BOTTOM;
        let mut needs_recv = false;
        let mut arms = Vec::with_capacity(identities.len());
        for &input in inputs {
            self.invalidate_local_array(input);
        }
        for &identity in identities {
            let (arm, ret) = self.select_call_arm(s, identity, receiver, inputs, origin)?;
            result = self.types.join(result, ret);
            needs_recv |= arm.receiver;
            arms.push(arm);
        }
        let arms = self.dispatch_arms.intern(arms.as_slice());
        let arg_tys = match spread {
            Some(at) => {
                let (mut arguments, element) = self.spread_types(inputs, at);
                arguments.push(self.types.array(element));
                self.types.tuple(&arguments)
            }
            None => self.types.tuple(inputs),
        };
        let helper = self.helpers.dispatchers.insert(Dispatcher {
            result,
            callee_ty,
            arms,
            arg_tys,
            recv_ty: receiver.filter(|_| needs_recv),
            spread,
        });
        let offset = origin.offset();
        if hir_compat::has_source_offset(offset) {
            self.helpers.offsets.entry(helper).or_insert(offset);
        }
        Ok((helper, needs_recv, result))
    }

    /// A fresh return retains literal values that its writable object layout widens.
    pub(super) fn fresh_result_type(&mut self, expr: &'h Expr, stored: Ty) -> Ty {
        match expr {
            Expr::Null => return Ty::NULL,
            Expr::Undefined => return Ty::VOID,
            Expr::Array(items, _) if items.is_empty() => return self.types.array(Ty::NEVER),
            _ => {}
        }
        if let Some(literal) = self.literal_type(expr) {
            return literal;
        }
        let TyKind::Object { props, index } = self.types.kind(stored) else {
            return stored;
        };
        let Some(pairs) = self.index.expressions.object_fields(expr) else {
            return stored;
        };
        let mut refined: Option<Vec<_>> = None;
        for (i, (name, operand)) in pairs.enumerate() {
            let Some((at, field)) = self.types.named_field(props, i, name) else {
                continue;
            };
            let ty = field.ty;
            let value = self.fresh_result_type(operand, ty);
            if value != ty || refined.is_some() {
                refined.get_or_insert_with(|| self.types.object_slice(props).to_vec())[at].ty =
                    value;
            }
        }
        refined.map_or(stored, |fields| self.types.object(&fields, index))
    }
}
