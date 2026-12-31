//! Resolve guest promise handlers and timer callbacks.
use super::*;
use crate::engine::statics::{Adoption, CombinatorInput, Settlement};
use perry_mir::Combinator;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn settle_promise(&mut self, promise: Ty, value: Ty, reason: Ty) {
        let layout = Layout::Promise(value, self.types.join_reasons(Ty::BOTTOM, reason));
        self.types.store(promise, layout);
    }

    pub(super) fn promise_reason(&mut self, ty: Ty) -> Ty {
        match self.types.kind(ty) {
            TyKind::Layout(Layout::Promise(_, reason)) => reason,
            TyKind::Union(_) => {
                let mut reason = Ty::BOTTOM;
                for alt in self.types.alternatives(ty).to_vec() {
                    let next = self.promise_reason(alt);
                    reason = self.types.join_reasons(reason, next);
                }
                reason
            }
            TyKind::Dynamic => Ty::BOXED_REASON,
            TyKind::Open => Ty::OPEN,
            _ => Ty::BOTTOM,
        }
    }

    /// These promises expose their original rejection, including through nested containers.
    pub(super) fn observe_promise_rejections(&mut self, values: &[Ty]) {
        let mut reasons = Vec::new();
        for &value in values {
            self.types.holds(value, &mut |types, ty| {
                if let Some(Layout::Promise(_, reason)) = types.layout(ty) {
                    reasons.push(reason);
                }
                false
            });
        }
        for reason in reasons {
            self.observe_exception(reason);
        }
    }

    pub(super) fn eval_static_call(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        method: crate::engine::statics::StaticMethod,
        args: &'h [Expr],
    ) -> Result<Ty> {
        use crate::engine::statics::StaticMethod::*;
        let args_ty = self.eval_args(s, args)?;
        let first = args_ty.first().copied().unwrap_or(Ty::VOID);
        let (settled, reason) = match method {
            Resolve(_) if first == Ty::DYNAMIC => {
                let template = self
                    .index
                    .runtime_template(Runtime::PromiseResolve.name())?;
                return self.member_call(s.inst, expr, template, None, (args_ty, None));
            }
            Resolve(_) => {
                let (plan, reason) = self.adoption(s.inst, first, Adoption::Observe)?;
                self.record_site(s.inst, expr, SiteResolution::Static(Resolve(plan)));
                let settled = self.types.promise_rejecting(plan.value(), reason);
                let promise = self.created(s.inst, expr, settled);
                if let ([_], TyKind::Layout(Layout::Promise(slot, _))) =
                    (args, self.types.kind(promise))
                    && matches!(plan, Settlement::Direct(_))
                {
                    self.record_coercion(s.inst, first, slot);
                }
                return Ok(promise);
            }
            Reject => {
                self.record_site(s.inst, expr, SiteResolution::Static(Reject));
                if let Some(value) = args.first() {
                    self.record_throw(s, value, first)?;
                }
                (Ty::NEVER, self.caught_reason(first).unwrap_or(first))
            }
            Combine(combinator, _) => {
                let source = self.settled(first);
                if source == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                let native = match args {
                    [input] => self.combinator_input(s.inst, combinator, source, input)?,
                    _ => None,
                };
                // A native reaction stores the settled bits directly. When the result
                // widens, the guest reaction must convert them within the same job.
                let output = self.site_mut(s.inst, expr)?.object;
                let native = native.and_then(|(input, reason)| {
                    let Some(output) = output else {
                        return Some((input, reason));
                    };
                    let payload = self.awaited_type(output);
                    let slot = match (combinator, self.types.layout(payload)) {
                        (Combinator::All, Some(Layout::Array(item))) => item,
                        (Combinator::Race, _) => payload,
                        _ => return None,
                    };
                    if slot == input.element() {
                        return Some((input, reason));
                    }
                    match input {
                        Settlement::Direct(value) => {
                            self.record_coercion(s.inst, value, slot);
                            Some((Settlement::Direct(slot), reason))
                        }
                        Settlement::Native(_) => (self.argument_key(slot)
                            == self.argument_key(input.element()))
                        .then_some((input, reason)),
                    }
                });
                let Some((settlement, reason)) = native else {
                    let helper = match combinator {
                        Combinator::All => Runtime::PromiseAll,
                        Combinator::Race => Runtime::PromiseRace,
                    };
                    let template = self.index.runtime_template(helper.name())?;
                    return self.member_call(s.inst, expr, template, None, (args_ty, None));
                };
                if settlement.value() == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                self.record_site(
                    s.inst,
                    expr,
                    SiteResolution::Static(Combine(combinator, settlement)),
                );
                let value = settlement.element();
                match combinator {
                    Combinator::All => (self.types.array(value), reason),
                    Combinator::Race => (value, reason),
                }
            }
            PerformanceNow => return Ok(Ty::NUMBER),
            Unsupported(_) => return Ok(Ty::OPEN),
        };
        Ok(self.types.promise_rejecting(settled, reason))
    }

    /// Native collection registers all inputs at once. An iterator that can run guest
    /// code must instead open, step and register reactions inside the rejection boundary.
    fn combinator_input(
        &mut self,
        reader: InstanceId,
        combinator: Combinator,
        source: Ty,
        operand: &Expr,
    ) -> Result<Option<(CombinatorInput, Ty)>> {
        if matches!(operand, Expr::Array(items, _) if items.is_empty()) {
            return Ok(Some((Settlement::Direct(Ty::VOID), Ty::BOTTOM)));
        }
        let kind = self.types.kind(source);
        let collection = self.collection_kind(source).is_some();
        if !(matches!(
            kind,
            TyKind::Layout(Layout::Array(_) | Layout::Tuple(_))
                | TyKind::String
                | TyKind::Literal(_)
        ) || collection
            || kind.typed_array().is_some())
            || self.iterator_overridden(reader, source)
        {
            return Ok(None);
        }
        let Some(item) = self.iterated_item(source) else {
            return Ok(None);
        };
        let mut item = self.element_read(reader, source, item);
        if self.types.is_promise_ty(item) {
            // Coercing a promise to a wider payload adds an observable reaction.
            if self.types.strip_nullish(item).1.is_some() {
                return Ok(None);
            }
            // Collection cursors deliver boxed promises.
            item = if collection {
                Ty::DYNAMIC
            } else {
                self.settled(item)
            };
        }
        let action = match combinator {
            Combinator::All => Adoption::Observe,
            Combinator::Race => Adoption::Resolve,
        };
        self.typed_input(reader, item, action)
    }

    fn resolve_callback_call(
        &mut self,
        s: &mut EvalState,
        cb_ty: Ty,
        recv_ty: Option<Ty>,
        arg_tys: &[Ty],
        byte_offset: u32,
    ) -> Result<Option<(CallTarget, Ty)>> {
        let (result, target) = self.resolve_invocation(
            s,
            cb_ty,
            recv_ty,
            arg_tys,
            calls::CallOrigin::Callback(byte_offset, &[]),
        )?;
        Ok(target.map(|target| (target, result)))
    }

    pub(super) fn eval_new_promise(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        args: &'h [Expr],
        byte_offset: u32,
    ) -> Result<Ty> {
        let (promise, settlers) = self.settlement(s.inst, expr)?;
        let handles = self.settlement_arguments(settlers);
        let exec_ty = self
            .eval_args(s, args)?
            .first()
            .copied()
            .unwrap_or(Ty::VOID);
        if exec_ty == Ty::BOTTOM {
            return Ok(promise);
        }
        if let Some((executor, _)) =
            self.resolve_callback_call(s, exec_ty, None, &handles, byte_offset)?
        {
            self.record_executor(s.inst, expr, promise, executor, settlers);
        }
        Ok(promise)
    }

    fn settlement(&mut self, inst: InstanceId, expr: &Expr) -> Result<(Ty, [FunctionValue; 2])> {
        let settlers = self
            .index
            .expressions
            .index(expr)
            .and_then(|i| self.index.settlers.get(&i))
            .ok_or_else(|| Diagnostic::internal("missing promise settlement site"))?;
        let promise = Layout::Promise(Ty::BOTTOM, Ty::BOTTOM);
        let promise = self.constructed(inst, expr, promise)?;
        let [resolve, reject] = settlers.map(|template| {
            self.function_value(
                inst,
                FuncIdentity {
                    template,
                    capture_owner: CaptureOwner::Instance(inst),
                },
            )
        });
        Ok((promise, [resolve?, reject?]))
    }

    fn settlement_arguments(&mut self, settlers: [FunctionValue; 2]) -> [Ty; 2] {
        settlers.map(|handle| {
            let FunctionValue::Typed(identity) = handle else {
                return Ty::DYNAMIC;
            };
            let ty = self.types.func(identity);
            self.mark_escaping_env(ty);
            ty
        })
    }

    fn record_executor(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
        promise: Ty,
        call: CallTarget,
        settlers: [FunctionValue; 2],
    ) {
        let reason = self.call_throws(inst, call);
        self.settle_promise(promise, Ty::BOTTOM, reason);
        let supplied = match call.callee() {
            Some(FunctionTarget::Direct(target) | FunctionTarget::Closure(target)) => self
                .index
                .view(self.instances[target].template)
                .accepted_inputs(&settlers),
            Some(FunctionTarget::Dispatcher(_) | FunctionTarget::Boxed) => &settlers,
            None => &[],
        };
        let handles = std::array::from_fn(|i| supplied.get(i).copied());
        self.record_site(
            inst,
            expr,
            SiteResolution::Promise {
                promise,
                executor: PromiseExecutor { call, handles },
            },
        );
    }

    pub(super) fn may_have_then(&mut self, reader: InstanceId, ty: Ty) -> Result<bool> {
        let kind = self.types.kind(ty);
        if kind.is_promise() || matches!(kind, TyKind::WitCarrier(_)) || !self.may_be_object(ty) {
            return Ok(false);
        }
        if matches!(self.types.kind(ty), TyKind::Union(_)) {
            for alt in self.types.alternatives(ty).to_vec() {
                if self.may_have_then(reader, alt)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        if ty == Ty::DYNAMIC
            || self.types.is_open(ty)
            || matches!(self.types.kind(ty), TyKind::Caught(_))
        {
            return Ok(true);
        }
        let written = self.gains_member(reader, ty, "then");
        let field = if let Some(class) = self.types.class_of(ty) {
            let cid = self.class_insts[class].class;
            if [MemberKind::Getter, MemberKind::Method]
                .into_iter()
                .any(|kind| self.index.prototype_member(cid, "then", kind).is_some())
            {
                return Ok(true);
            }
            self.instance_field(class, "then")
        } else if let Some(props) = self.object_props_of(ty) {
            props
                .into_iter()
                .find(|prop| self.types.name_str(prop.name) == "then")
                .map(|p| p.ty)
        } else {
            None
        };
        Ok(written
            || field.is_some_and(|ty| {
                self.types.is_open(ty) || ty == Ty::DYNAMIC || self.types.has_func(ty)
            }))
    }

    /// Observing a native promise needs no property lookup. Resolving a second promise
    /// with its outcome can invoke a getter on the fulfilled value again.
    pub(super) fn adoption(
        &mut self,
        reader: InstanceId,
        input: Ty,
        action: Adoption,
    ) -> Result<(Settlement, Ty)> {
        if let Some((plan, reason)) = self.typed_input(reader, input, action)? {
            return Ok((plan.into(), reason));
        }
        self.make_dynamic(input);
        let target = self.runtime_instance(Runtime::AssimilateThenable, Some(reader))?;
        Ok((Settlement::Thenable(target), Ty::BOXED_REASON))
    }

    fn typed_input(
        &mut self,
        reader: InstanceId,
        input: Ty,
        action: Adoption,
    ) -> Result<Option<(CombinatorInput, Ty)>> {
        if self.types.is_promise_ty(input) {
            if self.is_boxed(input) {
                return Ok(None);
            }
            let payload = self.awaited_type(input);
            if action == Adoption::Observe || !self.may_have_then(reader, payload)? {
                return Ok(Some((
                    Settlement::Native(payload),
                    self.promise_reason(input),
                )));
            }
        } else {
            let ty = self.settled(input);
            if !self.may_have_then(reader, ty)? {
                return Ok(Some((Settlement::Direct(input), Ty::BOTTOM)));
            }
        }
        Ok(None)
    }

    pub(super) fn async_result(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        input: Ty,
    ) -> Result<Ty> {
        let site = self.index.expressions.index(expr);
        let key = (site, Runtime::AssimilateThenable);
        let primitive = matches!(
            site.and_then(|index| self.inst_sites[reader].get(&index)?.resolution),
            Some(SiteResolution::Primitive { .. })
        );
        let payload = self.runs_natively(reader)
            && self.instances[reader].template
                == self.index.runtime_template(Runtime::ReadPromise.name())?;
        let (plan, reason) = if primitive || payload {
            (Settlement::Direct(input), Ty::BOTTOM)
        } else {
            self.adoption(reader, input, Adoption::Resolve)?
        };
        if let Settlement::Thenable(target) = plan {
            self.generated_calls.by_body[reader].insert(key, target);
            self.link_call((reader, site), target, &Inputs::plain(&[(expr, input)]));
        } else {
            self.generated_calls.by_body[reader].remove(&key);
        }
        let thrown = self.instances[reader].throw_loc;
        self.write_reason(thrown, reason);
        Ok(plan.value())
    }

    pub(super) fn eval_await(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        operand: &'h Expr,
    ) -> Result<Ty> {
        let raw = self.eval_expr(s, operand)?;
        let (plan, reason) = self.adoption(s.inst, raw, Adoption::Observe)?;
        self.raise_type(reason);
        if let Settlement::Thenable(target) = plan {
            self.record_coercion(s.inst, raw, Ty::DYNAMIC);
            self.record_site(s.inst, expr, SiteResolution::DynamicAwait(target));
        } else {
            self.clear_site(s.inst, expr);
        }
        Ok(plan.value())
    }

    pub(super) fn eval_timer_start(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        name: &str,
        args: &'h [Expr],
        byte_offset: u32,
    ) -> Result<Ty> {
        let mut inputs = self.eval_args(s, args)?;
        let Some((&mut cb_ty, tail)) = inputs.split_first_mut() else {
            return Err(self.annotate_expr_error(
                s,
                diag!(codes::TYPE_MISMATCH, "{name} requires a callback function"),
                byte_offset,
            ));
        };
        let schedule = crate::engine::TimerSchedule {
            repeats: name == "setInterval",
            has_delay: name != "setImmediate" && !tail.is_empty(),
        };
        let extras = if schedule.has_delay
            && let Some((delay, extras)) = tail.split_first_mut()
        {
            *delay = Ty::NUMBER;
            extras
        } else {
            tail
        };
        if cb_ty == Ty::BOTTOM || extras.contains(&Ty::BOTTOM) {
            return Ok(Ty::TIMER);
        }
        self.mark_escaping_env(cb_ty);
        if let Some((cb_call, _)) =
            self.resolve_callback_call(s, cb_ty, Some(Ty::TIMER), extras, byte_offset)?
        {
            let inputs = self.types.tuple(&inputs);
            let helper = self.helpers.timers.insert(TimerRunner {
                schedule,
                cb_call,
                inputs,
            });
            self.record_site(s.inst, expr, SiteResolution::TimerStart { helper });
        }
        Ok(Ty::TIMER)
    }

    pub(super) fn eval_timer_clear(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        args: &'h [Expr],
    ) -> Result<Ty> {
        let arg_tys = self.eval_args(s, args)?;
        self.record_site(
            s.inst,
            expr,
            SiteResolution::TimerClear {
                arg_ty: arg_tys.first().copied(),
            },
        );
        Ok(Ty::VOID)
    }

    pub(super) fn awaited_type(&mut self, ty: Ty) -> Ty {
        match self.types.kind(ty) {
            TyKind::Layout(Layout::Promise(value, _)) => self.awaited_type(value),
            TyKind::Union(_) => TypeTable::try_map_children(self, ty, |solver, child| {
                let value = solver.awaited_type(child);
                (value != Ty::BOTTOM).then_some(value).ok_or(())
            })
            .unwrap_or(Ty::BOTTOM),
            _ => ty,
        }
    }
}
