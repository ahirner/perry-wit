//! Select typed call targets for finite sets of functions.
use super::calls::CallOrigin;
use super::*;
use crate::engine::boundary::TemplateView;

impl TemplateView<'_> {
    fn variadic(&self) -> bool {
        self.arguments.is_some() || self.source_params().any(|p| p.is_rest)
    }

    pub(super) fn accepted_inputs<'i>(&self, inputs: &'i [Ty]) -> &'i [Ty] {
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
        s: &mut EvalState<'h>,
        expr: &'h Expr,
    ) -> Result<Option<Ty>> {
        if let Expr::JsonStringify(value) | Expr::JsonStringifyFull(value, ..) = expr {
            // The serializer reads the value as a dynamic one: a function in it can be a getter
            // or a `toJSON` method, which the runtime module calls. A replacer function is given
            // the value's objects themselves and may write into them.
            let value_ty = self.eval_expr(s, value)?;
            self.read_dynamic(s.inst, value, value_ty);
            // The text is undefined for undefined, a function or a symbol, which a dynamic or
            // absent value, a `toJSON` method or a replacer can give.
            let mut silent = self.types.has_func(value_ty)
                || self
                    .types
                    .alternatives(&value_ty)
                    .iter()
                    .any(|&alternative| matches!(alternative, Ty::DYNAMIC | Ty::VOID | Ty::SYMBOL));
            let mut list = Ty::VOID;
            if let Expr::JsonStringifyFull(_, replacer, space) = expr {
                self.eval_expr(s, space)?;
                if !matches!(replacer.as_ref(), Expr::Null | Expr::Undefined) {
                    list = self.eval_coerced(s, replacer, Ty::DYNAMIC)?;
                    let callable =
                        matches!(replacer.as_ref(), Expr::Closure { .. } | Expr::FuncRef(_))
                            || self.types.has_func(list);
                    if callable || list == Ty::DYNAMIC {
                        self.constrain_array_element(value_ty, Ty::DYNAMIC);
                    }
                    if !callable {
                        let names =
                            builtins::iterated_element(self.ctx, self.decls, self.types, list)
                                .unwrap_or(Ty::DYNAMIC);
                        self.read_listed_keys(s.inst, names);
                    }
                    silent = true;
                }
            }
            if !self.runs_natively(s.inst) && value_ty != Ty::BOTTOM && list != Ty::BOTTOM {
                let hooks =
                    list != Ty::VOID || self.operand_may_call(s.inst, value, value_ty, true);
                let boxed = self.reflective_argument(value_ty, hooks);
                let args = [boxed, list, self.types.boolean_literal(hooks)];
                let template = self.index.runtime_template("stringify")?;
                let target =
                    self.request_instance(InstanceReq::new(template, &args, Some(s.inst)))?;
                self.record_site(s.inst, expr, SiteResolution::RuntimeCall { target, hooks });
            }
            let text = builtins::leaf_expr_type(self.ctx, self.types, expr);
            return Ok(Some(if silent {
                self.types.with_absences(text, Absence::Undefined)
            } else {
                text
            }));
        }

        Ok(None)
    }

    pub(super) fn select_call_arm(
        &mut self,
        s: &mut EvalState<'h>,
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
        // A fixed parameter after an array spread takes one of its elements or `undefined`,
        // and a rest parameter all of them.
        let expanded;
        let arg_tys = match spread {
            Some(at) if at < view.fixed_params() => {
                let mut inputs = self.spread_parameters(s.inst, arg_tys, at, view);
                if view.params.iter().any(|param| param.is_rest) {
                    inputs.extend(arg_tys.iter().skip(at).copied());
                }
                expanded = inputs;
                &expanded
            }
            _ => arg_tys,
        };
        if let Some(site) = view.kind.resolve_site()
            && let Some(&ty) = arg_tys.first()
        {
            if self.types.is_promise_ty(ty) {
                return Err(self.annotate_expr_error(
                    s,
                    Diagnostic::unsupported(
                        "resolving a Promise with another Promise is not supported yet",
                    ),
                    byte_offset,
                ));
            }
            if let Some(value) = args.and_then(|args| args.first()) {
                let loc = SiteEntry::promise(&self.inst_sites, identity.capture_owner, site)?;
                let target = self.read_loc(loc, s.inst);
                self.record_coercion(s.inst, value, ty, target);
            }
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
        let call_args = if source.is_some() && !view.kind.is_class_member() {
            arg_tys
        } else {
            view.accepted_inputs(arg_tys)
        };
        let type_args = self.eval_type_args(s.inst, type_args);
        let variable = spread.is_some();
        // An argument a source call omits is undefined.
        let mut padded = call_args.to_vec();
        if source.is_some() && !variable {
            padded.resize(padded.len().max(view.fixed_params()), Ty::VOID);
        }
        let (target, ret) = self.request_call(
            InstanceReq::new(identity.template, &padded, Some(s.inst))
                .given(call_args.len())
                .variable_arity(variable)
                .receiver(recv)
                .owner(identity.capture_owner)
                .type_args(&type_args)
                .at(byte_offset),
        )?;
        self.check_callback_params(s.inst, target, arg_tys, byte_offset)?;
        Ok((
            DispatchArm {
                next: None,
                identity,
                target,
                receiver: recv.is_some(),
            },
            ret,
        ))
    }

    pub(super) fn callback_dispatcher(
        &mut self,
        s: &mut EvalState<'h>,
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
                let (known, variadic) = inputs.split_at(at.min(inputs.len()));
                let element = variadic
                    .iter()
                    .fold(Ty::BOTTOM, |joined, &ty| self.types.join(joined, ty));
                let mut arguments = known.to_vec();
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
        let Some(pairs) =
            hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        else {
            return stored;
        };
        let mut refined: Option<Vec<_>> = None;
        for (i, (name, operand)) in pairs.enumerate() {
            let Some(at) = self
                .types
                .matching_field_index(props, i, |id| self.types.name_str(id) == name)
            else {
                continue;
            };
            let ty = self.types.object_slice(props)[at].ty;
            let value = self.fresh_result_type(operand, ty);
            if value != ty || refined.is_some() {
                refined.get_or_insert_with(|| self.types.object_slice(props).to_vec())[at].ty =
                    value;
            }
        }
        refined.map_or(stored, |fields| self.types.object(&fields, index))
    }
}
