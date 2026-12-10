//! Contextual typing for built-in callbacks.
use super::calls::CallOrigin;
use super::*;
use crate::collections::Yield::Pair;
use crate::engine::boundary::TemplateView;
use crate::methods::{Callback as Cb, Method, MethodResult, ReplacementArg};

#[derive(Clone, Copy)]
pub(super) enum DispatchSite<'h> {
    Call(Option<Ty>, CallOrigin<'h>),
    Builtin,
}

impl TemplateView<'_> {
    pub(super) fn accepted_inputs<'i>(&self, inputs: &'i [Ty]) -> &'i [Ty] {
        if self.argc.is_some() || self.params.iter().any(|p| p.is_rest) {
            inputs
        } else {
            inputs.get(..self.params.len()).unwrap_or(inputs)
        }
    }

    /// The source parameters before a rest parameter, without the hidden argument count.
    pub(super) fn fixed_params(&self) -> usize {
        let declared = self.params.len() - usize::from(self.argc.is_some());
        self.params
            .iter()
            .take(declared)
            .position(|param| param.is_rest)
            .unwrap_or(declared)
    }
}

impl<'h, 'a> Solver<'h, 'a> {
    fn is_primitive_stringify_ty(&self, ty: Ty) -> bool {
        match self.types.kind(ty) {
            TyKind::Number
            | TyKind::NumberLiteral(_)
            | TyKind::Int32
            | TyKind::Integer(_)
            | TyKind::String
            | TyKind::Literal(_)
            | TyKind::Boolean
            | TyKind::BooleanLiteral(_)
            | TyKind::Null
            | TyKind::Void => true,
            TyKind::Union(span) => self
                .types
                .ty_slice(span)
                .iter()
                .all(|&m| self.is_primitive_stringify_ty(m)),
            _ => false,
        }
    }

    fn is_fresh_plain_stringify(&self, expr: &Expr, ty: Ty) -> bool {
        if self.is_primitive_stringify_ty(ty) {
            return true;
        }
        let TyKind::Object { props, index: None } = self.types.kind(ty) else {
            return false;
        };
        let Some(mut fields) =
            hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        else {
            return false;
        };
        let props = self.types.object_slice(props);
        fields.all(|(name, value)| {
            name != "toJSON"
                && !matches!(value, Expr::FuncRef(_) | Expr::Closure { .. })
                && props
                    .iter()
                    .find(|p| self.types.name_str(p.name) == name)
                    .is_some_and(|p| self.is_fresh_plain_stringify(value, p.ty))
        })
    }

    pub(super) fn try_eval_callback_intrinsic(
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
            if let Expr::JsonStringifyFull(_, replacer, space) = expr {
                self.eval_expr(s, space)?;
                if !matches!(replacer.as_ref(), Expr::Null | Expr::Undefined) {
                    // The runtime module applies the replacer, a dynamic value to it. A replacer
                    // list names the properties the serializer reads, inherited getters too; a
                    // function expression, which boxing leaves dynamic, is no list.
                    let list = self.eval_coerced(s, replacer, Ty::DYNAMIC)?;
                    let function =
                        matches!(replacer.as_ref(), Expr::Closure { .. } | Expr::FuncRef(_));
                    let callable = function || self.types.has_func(list);
                    if callable || list == Ty::DYNAMIC {
                        self.constrain_array_element(value_ty, Ty::DYNAMIC);
                    }
                    if !callable {
                        let names = builtins::iterated_element(self.ctx, self.types, list)
                            .unwrap_or(Ty::DYNAMIC);
                        self.read_listed_keys(s.inst, names);
                    }
                    self.demand_runtime(s.inst, Runtime::Stringify)?;
                    silent = true;
                } else {
                    self.demand_guest_runtime(s.inst, Runtime::Stringify)?;
                }
            } else if !self.is_fresh_plain_stringify(value, value_ty) {
                self.demand_guest_runtime(s.inst, Runtime::Stringify)?;
            }
            let text = builtins::leaf_expr_type(self.ctx, self.types, expr);
            return Ok(Some(if silent {
                self.types.with_absences(text, Absence::Undefined)
            } else {
                text
            }));
        }
        if let Some((items, key_fn)) = hir_compat::map_group_by(expr)? {
            let src = self.eval_expr(s, items)?;
            if src == Ty::BOTTOM {
                return Ok(Some(Ty::BOTTOM));
            }
            let elem = self.iterated_element_of(s.inst, src)?.unwrap_or(Ty::OPEN);
            if elem == Ty::BOTTOM {
                return Ok(Some(Ty::BOTTOM));
            }
            let Some(key) =
                self.contextual_callback(s, expr, key_fn, &Pair(Ty::NUMBER, elem).indexed_args())?
            else {
                return Ok(None);
            };
            if key == Ty::BOTTOM {
                return Ok(Some(key));
            }
            let values = self.types.array(elem);
            let map = self.types.generic(
                shapes::TypeName::new(self.ctx, "Map".into()),
                &[key, values],
            );
            self.record_site(s.inst, expr, SiteResolution::BranchResult(map));
            return Ok(Some(map));
        }

        if let Expr::ArrayFromMapped {
            iterable,
            map_fn,
            this_arg,
        } = expr
        {
            let src = self.eval_expr(s, iterable)?;
            if src == Ty::BOTTOM {
                return Ok(Some(Ty::BOTTOM));
            }
            if let Some(this) = this_arg {
                self.eval_expr(s, this)?;
            }
            let len_name = self.types.intern_name("length");
            let src_def = self.types.strip_nullish(src).0;
            let is_array_like = match self.types.kind(src_def) {
                TyKind::Object { props, .. } => self
                    .types
                    .object_slice(props)
                    .iter()
                    .any(|p| p.name == len_name),
                _ => {
                    matches!(iterable.as_ref(), Expr::Object(p) if p.iter().any(|(k, _)| k == "length"))
                }
            };
            let elem = if is_array_like {
                let needs_hook = self.object_props_of(src).is_none_or(|props| {
                    props
                        .iter()
                        .find(|p| self.types.name_str(p.name) == "length")
                        .is_none_or(|p| self.may_invoke_to_primitive(p.ty))
                });
                if needs_hook {
                    self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
                }
                Ty::VOID
            } else {
                self.iterated_element_of(s.inst, src)?.unwrap_or(Ty::OPEN)
            };
            return self.eval_method_callback(
                s,
                expr,
                map_fn,
                &Pair(Ty::NUMBER, elem).indexed_args(),
                MethodResult::Mapped,
                MethodResultArgs::receiver_only(src),
                false,
            );
        }

        Ok(None)
    }

    pub(super) fn eval_callback_method(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        raw_obj: Ty,
        method: Method,
        first_arg: &'h Expr,
        second_arg: Option<&'h Expr>,
    ) -> Result<Option<Ty>> {
        let Some(cb_kind) = method.callback() else {
            return Ok(None);
        };
        let obj_ty = self.resolve_cell_read(s.inst, raw_obj);
        if obj_ty == Ty::BOTTOM {
            return Ok(Some(Ty::BOTTOM));
        }
        let (stripped, _) = self.types.strip_nullish(obj_ty);
        let mut result_args = MethodResultArgs::receiver_only(raw_obj);
        let replacement: Vec<_>;
        let mut callback = first_arg;
        let inputs: &[Ty] = if matches!(cb_kind, Cb::Collection) {
            let TyKind::Generic { base, args } = self.types.kind(stripped) else {
                return Ok(None);
            };
            let Some(entry) = crate::source::CollectionKind::from_type_name(base.get(self.ctx))
                .and_then(|kind| kind.entry(self.types.ty_slice(args)))
            else {
                return Ok(None);
            };
            &entry.callback_args(stripped)
        } else if matches!(cb_kind, Cb::Replacement) {
            let Some(cb) = second_arg else {
                return Ok(None);
            };
            let search = self.eval_expr(s, first_arg)?;
            let search = self.search_pattern(s.inst, first_arg, search);
            if search == TyKind::Bottom {
                self.eval_expr(s, cb)?;
                return Ok(Some(Ty::BOTTOM));
            }
            let captures = match search {
                TyKind::String | TyKind::Literal(_) => Some((0, false)),
                TyKind::Regex(shape) => shape.captures,
                _ => None,
            };
            replacement = if let Some(shape) = captures {
                let slot = self.types.with_absences(Ty::STRING, Absence::Undefined);
                ReplacementArg::layout(Ty::STRING, Ty::NUMBER, Ty::STRING, Some((slot, shape)))
                    .map(|arg| match arg {
                        ReplacementArg::Value(ty) | ReplacementArg::Capture(ty, _) => ty,
                        ReplacementArg::Groups(ty) => self.types.object(&[], Some(ty)),
                    })
                    .collect()
            } else {
                vec![Ty::STRING]
            };
            callback = cb;
            &replacement
        } else {
            if matches!(cb_kind, Cb::Comparator) && matches!(first_arg, Expr::Undefined) {
                return Ok(None);
            }
            let Some(elem) = builtins::iterated_element(self.ctx, self.types, stripped) else {
                return Ok(None);
            };
            let input_array = if self.arrays.contains(self.types, raw_obj) {
                raw_obj
            } else {
                stripped
            };
            result_args.sparse_arrays = self.hir.sparse_arrays;
            if matches!(cb_kind, Cb::Fold) {
                let acc = match second_arg {
                    Some(init) => self.eval_expr(s, init)?,
                    None => elem,
                };
                result_args.arg0 = Some(acc);
                &Pair(Ty::NUMBER, elem).reducer_args(input_array, acc)
            } else if matches!(cb_kind, Cb::Comparator) {
                let elem = self.types.exclude_absences(elem, Absence::Undefined);
                &[elem, elem]
            } else {
                let elem = if matches!(cb_kind, Cb::AllIndices) {
                    self.types.with_absences(elem, Absence::Undefined)
                } else {
                    elem
                };
                &Pair(Ty::NUMBER, elem).callback_args(input_array)
            }
        };
        let result = self.eval_method_callback(
            s,
            expr,
            callback,
            inputs,
            method.result_rule(),
            result_args,
            matches!(cb_kind, Cb::Comparator | Cb::Replacement),
        )?;
        Ok(result)
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_method_callback(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        callback: &'h Expr,
        inputs: &[Ty],
        rule: MethodResult,
        call: MethodResultArgs<'_>,
        coerces_result: bool,
    ) -> Result<Option<Ty>> {
        if inputs.contains(&Ty::BOTTOM) {
            return Ok(Some(Ty::BOTTOM));
        }
        let Some(result) = self.contextual_callback(s, expr, callback, inputs)? else {
            return Ok(None);
        };
        if coerces_result && self.may_invoke_to_primitive(result) {
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
        }
        Ok(Some(self.method_result(
            s.inst,
            rule,
            MethodResultArgs {
                callback_result: Some(result),
                ..call
            },
        )))
    }

    pub(super) fn select_call_arm(
        &mut self,
        s: &mut EvalState<'h>,
        identity: FuncIdentity,
        recv_ty: Option<Ty>,
        arg_tys: &[Ty],
        invocation: CallOrigin<'h>,
    ) -> Result<(DispatchArm, Ty, usize)> {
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
                let mut inputs = self.spread_inputs(arg_tys, at, view.fixed_params());
                if view.params.iter().any(|param| param.is_rest) {
                    inputs.extend(arg_tys.iter().skip(at).copied());
                }
                expanded = inputs;
                &expanded
            }
            _ => arg_tys,
        };
        let is_promise_handle =
            self.apply_promise_handle_call(s, identity, arg_tys, args, byte_offset)?;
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
        self.check_callback_params(s.inst, view, arg_tys, byte_offset)?;
        let recv = recv_ty
            .filter(|_| view.uses_this && !view.captures_this)
            .map(Receiver::Object);
        let call_args = if is_promise_handle {
            arg_tys.get(..1).unwrap_or(&[])
        } else if source.is_some() && !view.kind.is_class_member() {
            arg_tys
        } else {
            view.accepted_inputs(arg_tys)
        };
        let type_args = self.eval_type_args(s.inst, type_args);
        let variable = source.is_some_and(|c| c.args.plain().is_none());
        // An argument a source call omits is undefined.
        let mut padded = call_args.to_vec();
        if source.is_some() && !variable && !is_promise_handle {
            padded.resize(padded.len().max(view.fixed_params()), Ty::VOID);
        }
        let target = self.request_instance(
            InstanceReq::new(identity.template, &padded, Some(s.inst))
                .given(call_args.len())
                .variable_arity(variable)
                .receiver(recv)
                .owner(identity.capture_owner)
                .type_args(&type_args)
                .at(byte_offset),
        )?;
        self.propagate_writes(s.inst, target);
        let ret = self.read_loc(self.instances[target].return_loc, s.inst);
        Ok((
            DispatchArm {
                next: None,
                identity,
                target,
                receiver: recv.is_some(),
            },
            ret,
            call_args.len(),
        ))
    }

    pub(super) fn callback_dispatcher(
        &mut self,
        s: &mut EvalState<'h>,
        callee_ty: Ty,
        identities: &[FuncIdentity],
        inputs: &[Ty],
        site: DispatchSite<'h>,
    ) -> Result<(HelperId, bool, Ty)> {
        // The dispatcher passes positional arguments: after an array spread, each position up
        // to the widest arm takes one of its elements or `undefined`. When an arm takes rest
        // parameters or reads `arguments`, the dispatcher instead passes the spread as one array
        // and each arm binds it as the source call would.
        let expanded;
        let mut spread = None;
        let inputs = match site {
            DispatchSite::Call(_, CallOrigin::Source(_, Some(at))) => {
                let views = identities.iter().map(|id| self.index.view(id.template));
                if views
                    .clone()
                    .any(|view| view.argc.is_some() || view.params.iter().any(|p| p.is_rest))
                {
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
        let (receiver, origin, mut width) = match site {
            DispatchSite::Call(receiver, origin @ CallOrigin::Source(..)) if spread.is_some() => {
                (receiver, origin, inputs.len())
            }
            DispatchSite::Call(receiver, CallOrigin::Source(call, _)) => (
                receiver,
                CallOrigin::Callback(call.offset, call.type_args),
                inputs.len(),
            ),
            DispatchSite::Call(receiver, callback) => (receiver, callback, inputs.len()),
            DispatchSite::Builtin => (None, CallOrigin::Callback(0, &[]), 0),
        };
        let mut result = Ty::BOTTOM;
        let mut needs_recv = false;
        let mut arms = Vec::with_capacity(identities.len());
        for &input in inputs {
            self.invalidate_conservative_cell(input);
        }
        for &identity in identities {
            let (arm, ret, count) = self.select_call_arm(s, identity, receiver, inputs, origin)?;
            width = width.max(count);
            result = self.types.join(result, ret);
            needs_recv |= arm.receiver;
            arms.push(arm);
        }
        let arms = self.intern_dispatch_arms(&arms);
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
            None => self.types.tuple(&inputs[..width]),
        };
        let helper = self.intern_helper(
            HelperSpec::Dispatcher {
                result,
                callee_ty,
                arms,
                arg_tys,
                recv_ty: receiver.filter(|_| needs_recv),
                spread,
            },
            origin.offset(),
        );
        Ok((helper, needs_recv, result))
    }

    fn contextual_callback(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        callback: &'h Expr,
        inputs: &[Ty],
    ) -> Result<Option<Ty>> {
        let literal = matches!(callback, Expr::Closure { .. });
        let ident = if let Expr::Closure { func_id, .. } = callback {
            let Some(template) = self.index.template_of_func(*func_id) else {
                return Ok(None);
            };
            self.closure_identity(s.inst, template)
        } else {
            // A callback can take its environment in a later pass, which retires its direct
            // target.
            self.clear_site(s.inst, callback);
            let value = self.eval_expr(s, callback)?;
            if value == Ty::BOTTOM {
                return Ok(Some(value));
            }
            if value == Ty::DYNAMIC {
                for &ty in inputs {
                    self.make_dynamic(ty);
                }
                let target = self.boxed_dispatcher(expr.byte_offset().unwrap_or_default());
                self.record_operand_use(s.inst, callback, OperandUse::Callback(target));
                return Ok(Some(value));
            }
            if let Some(idents) = self.types.func_dispatch_members(value, false) {
                let (helper, _, ret) =
                    self.callback_dispatcher(s, value, &idents, inputs, DispatchSite::Builtin)?;
                self.record_operand_use(
                    s.inst,
                    callback,
                    OperandUse::Callback(FunctionTarget::Dispatcher(helper)),
                );
                return Ok(Some(ret));
            }
            let TyKind::Func(ident) = self.types.kind(value) else {
                return Ok(None);
            };
            ident
        };
        let cb_view = self.index.view(ident.template);
        let caller_tid = self.instances[s.inst].template;
        let caller_is_env = self.is_escaping_env(caller_tid, s.inst);
        let keep_inline = literal
            && (matches!(expr, Expr::JsonStringifyFull(..))
                || cb_view.captures_this
                || cb_view.captures_new_target
                || (caller_is_env && !self.index.template_captures(ident.template).is_empty()));
        let inputs = cb_view.accepted_inputs(inputs);
        let pass_env = !literal && self.is_escaping_env(ident.template, s.inst);
        let mut request =
            InstanceReq::new(ident.template, inputs, Some(s.inst)).owner(ident.capture_owner);
        if !pass_env {
            request = request
                .receiver(keep_inline.then_some(s.receiver).flatten())
                .callback(keep_inline);
        }
        let target = self.request_instance(request)?;
        if pass_env {
            self.record_operand_use(
                s.inst,
                callback,
                OperandUse::Callback(FunctionTarget::Closure(target)),
            );
        } else {
            self.record_site(s.inst, callback, SiteResolution::Callback { target });
        }
        Ok(Some(
            self.read_loc(self.instances[target].return_loc, s.inst),
        ))
    }
}
