//! Resolve guest promise handlers and timer callbacks.
use super::*;
use crate::source::{Adoption, CombinatorInput, Settlement};
use perry_mir::Combinator;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn rejection_location(&mut self, value: LocId) -> LocId {
        *self
            .promise_rejections
            .entry(value)
            .or_insert_with(|| self.facts.alloc(Ty::BOTTOM))
    }

    pub(super) fn reject_cell(&mut self, value: LocId, reason: Ty) {
        let rejected = self.rejection_location(value);
        self.write_reason(rejected, reason);
    }

    pub(super) fn contextual_promise(
        &mut self,
        reader: InstanceId,
        declared: Ty,
        value: Ty,
    ) -> Option<Ty> {
        let (present, absence) = self.types.strip_nullish(declared);
        let TyKind::Promise(fulfilled, _) = self.types.kind(present) else {
            return None;
        };
        if value == Ty::DYNAMIC {
            return Some(value);
        }
        if self.types.is_open(fulfilled) || !self.types.is_promise_ty(value) {
            return None;
        }
        let (value, _) = self.types.strip_nullish(value);
        let layout = self.promise_layout(reader, fulfilled, value);
        Some(self.types.with_absences(layout, absence))
    }

    pub(super) fn promise_layout(&mut self, reader: InstanceId, declared: Ty, promise: Ty) -> Ty {
        let actual = self.awaited_type(reader, promise);
        if actual == Ty::BOTTOM {
            return actual;
        }
        if actual == Ty::DYNAMIC {
            return promise;
        }
        let fulfilled = self.result_layout(reader, declared, actual);
        let reason = self.promise_reason(reader, promise);
        self.types.promise_rejecting(fulfilled, reason)
    }

    pub(super) fn promise_reason(&mut self, reader: InstanceId, ty: Ty) -> Ty {
        match self.types.kind(ty) {
            TyKind::Promise(_, reason) => reason,
            TyKind::Cell {
                loc,
                kind: CellKind::Promise,
            } => {
                let rejected = self.rejection_location(loc);
                self.facts.read_storage(reader, rejected).1
            }
            TyKind::Union(_) => {
                let mut reason = Ty::BOTTOM;
                for alt in self.types.alternatives(&ty).to_vec() {
                    let next = self.promise_reason(reader, alt);
                    reason = self.types.join_reasons(reason, next);
                }
                reason
            }
            TyKind::Dynamic => Ty::BOXED_REASON,
            TyKind::Open | TyKind::TypeVar(_) => Ty::OPEN,
            _ => Ty::BOTTOM,
        }
    }

    /// A fixed storage layout can discard the source's rejection type, including in an aggregate.
    pub(super) fn observe_erased_rejections(&mut self, reader: InstanceId, source: Ty, target: Ty) {
        if source == target || !self.types.may_store_promise(target) {
            return;
        }
        if let TyKind::Promise(value, allowed) = self.types.kind(target)
            && self.types.is_promise_ty(source)
        {
            let reason = self.promise_reason(reader, source);
            if self.types.join_reasons(allowed, reason) != allowed {
                self.observe_exception(reason);
            }
            let inner = self.awaited_type(reader, source);
            if inner != value && self.types.may_store_promise(value) {
                self.observe_promise_rejections(reader, &[inner]);
            }
        } else {
            self.observe_promise_rejections(reader, &[source]);
        }
    }

    /// These promises expose their original rejection, including through nested containers.
    pub(super) fn observe_promise_rejections(&mut self, reader: InstanceId, values: &[Ty]) {
        let mut pending = values.to_vec();
        let mut seen = BitSet::default();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty.index()) {
                continue;
            }
            match self.types.kind(ty) {
                TyKind::Cell { loc, kind } => {
                    if kind.is_promise() {
                        let reason = self.promise_reason(reader, ty);
                        self.observe_exception(reason);
                    }
                    pending.push(self.facts.read_storage(reader, loc).1);
                }
                TyKind::Promise(value, reason) => {
                    self.observe_exception(reason);
                    pending.push(value);
                }
                kind @ (TyKind::Object { .. }
                | TyKind::Tuple(_)
                | TyKind::Union(_)
                | TyKind::Variant(_)
                | TyKind::Array(_)
                | TyKind::Generic { .. }) => {
                    pending.extend(self.types.children(kind));
                }
                _ => {}
            }
        }
    }

    pub(super) fn eval_static_call(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        method: crate::source::StaticMethod,
        args: &'h [Expr],
    ) -> Result<Ty> {
        use crate::source::StaticMethod::*;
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
                let (plan, reason) = self.adoption(s.inst, first, 0, Adoption::Observe)?;
                self.record_site(s.inst, expr, SiteResolution::Static(Resolve(plan)));
                (plan.value(), reason)
            }
            Reject => {
                self.record_site(s.inst, expr, SiteResolution::Static(Reject));
                if let Some(value) = args.first() {
                    self.record_throw(s, value, first)?;
                }
                (Ty::NEVER, self.caught_reason(first).unwrap_or(first))
            }
            Combine(combinator, _) => {
                let source = self.resolve_cell_read(s.inst, first);
                if source == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                let native = match args {
                    [input] => self.combinator_input(s.inst, combinator, source, input)?,
                    _ => None,
                };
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
            TyKind::Array(_) | TyKind::Tuple(_) | TyKind::String | TyKind::Literal(_)
        ) || collection
            || builtins::typed_array(self.ctx, self.decls, kind).is_some())
            || self.iterator_overridden(reader, source, operand)
        {
            return Ok(None);
        }
        let Some(item) = builtins::iterated_element(self.ctx, self.decls, self.types, source)
        else {
            return Ok(None);
        };
        let mut item = self.element_read(reader, operand, source, item);
        if self.types.is_promise_ty(item) {
            // Coercing a promise to a wider payload adds an observable reaction.
            if self.types.strip_nullish(item).1.is_some() {
                return Ok(None);
            }
            // Collection cursors deliver boxed promises.
            item = if collection {
                Ty::DYNAMIC
            } else {
                self.resolve_cell_read(reader, item)
            };
        }
        let action = match combinator {
            Combinator::All => Adoption::Observe,
            Combinator::Race => Adoption::Resolve,
        };
        self.typed_input(reader, item, 0, action)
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
        let (value_loc, settlers) = self.settlement(s.inst, expr)?;
        let handles = self.settlement_arguments(settlers);
        let exec_ty = self
            .eval_args(s, args)?
            .first()
            .copied()
            .unwrap_or(Ty::VOID);
        let promise_cell = self.types.cell(value_loc, CellKind::Promise);
        if exec_ty == Ty::BOTTOM {
            return Ok(promise_cell);
        }
        if let Some((executor, _)) =
            self.resolve_callback_call(s, exec_ty, None, &handles, byte_offset)?
        {
            self.record_executor(s.inst, expr, value_loc, executor, settlers);
        }
        Ok(promise_cell)
    }

    fn settlement(&mut self, inst: InstanceId, expr: &Expr) -> Result<(LocId, [FunctionValue; 2])> {
        let settlers = self
            .index
            .expressions
            .index(expr)
            .and_then(|i| self.index.settlers.get(i))
            .ok_or_else(|| Diagnostic::internal("missing promise settlement site"))?;
        let (entry, value_loc, _) = self.storage_site(inst, expr, CellKind::Promise)?;
        entry
            .resolution
            .get_or_insert(SiteResolution::Cell(value_loc));
        let [resolve, reject] = settlers.map(|template| {
            self.function_value(
                inst,
                FuncIdentity {
                    template,
                    capture_owner: CaptureOwner::Instance(inst),
                },
            )
        });
        Ok((value_loc, [resolve?, reject?]))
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
        value_loc: LocId,
        call: CallTarget,
        settlers: [FunctionValue; 2],
    ) {
        let reason = self.call_throws(inst, call);
        self.reject_cell(value_loc, reason);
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
                value_loc,
                executor: PromiseExecutor { call, handles },
            },
        );
    }

    pub(super) fn may_have_then(
        &mut self,
        reader: InstanceId,
        ty: Ty,
        offset: u32,
    ) -> Result<bool> {
        if self.types.kind(ty).is_promise() || !self.may_be_object(ty) {
            return Ok(false);
        }
        if matches!(self.types.kind(ty), TyKind::Union(_)) {
            for alt in self.types.alternatives(&ty).to_vec() {
                if self.may_have_then(reader, alt, offset)? {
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
        let written = self.facts.has_source(reader, DynamicSource::ThenWrite);
        let field = if let Some(class) = self.resolve_class_inst(reader, ty, offset)? {
            let cid = self.class_insts[class].class;
            if [MemberKind::Getter, MemberKind::Method]
                .into_iter()
                .any(|kind| self.index.prototype_member(cid, "then", kind).is_some())
            {
                return Ok(true);
            }
            self.class_field_loc(class, "then")
                .map(|loc| self.facts.read_storage(reader, loc).1)
        } else if let Some(props) = self.object_props_of(ty) {
            props
                .into_iter()
                .find(|prop| self.types.name_str(prop.name) == "then")
                .map(|p| p.ty)
        } else {
            let kind = self.types.kind(ty);
            return Ok(written
                && (kind.is_array()
                    || matches!(
                        kind,
                        TyKind::Func(_) | TyKind::Tuple(_) | TyKind::ClassConstructor(_)
                    )));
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
        offset: u32,
        action: Adoption,
    ) -> Result<(Settlement, Ty)> {
        if let Some((plan, reason)) = self.typed_input(reader, input, offset, action)? {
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
        offset: u32,
        action: Adoption,
    ) -> Result<Option<(CombinatorInput, Ty)>> {
        if self.types.is_promise_ty(input) {
            let payload = self.awaited_type(reader, input);
            if action == Adoption::Observe || !self.may_have_then(reader, payload, offset)? {
                return Ok(Some((
                    Settlement::Native(payload),
                    self.promise_reason(reader, input),
                )));
            }
        } else {
            let ty = self.resolve_cell_read(reader, input);
            if !self.may_have_then(reader, ty, offset)? {
                return Ok(Some((Settlement::Direct(input), Ty::BOTTOM)));
            }
        }
        Ok(None)
    }

    pub(super) fn async_result(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        input: Value,
        offset: u32,
    ) -> Result<(Ty, Provenance)> {
        let site = self.index.expressions.index(expr);
        let key = (
            super::protocol::position(site),
            Runtime::AssimilateThenable as u32,
        );
        let primitive = matches!(
            site.and_then(|index| self.inst_sites[reader].get(index)?.resolution),
            Some(SiteResolution::Primitive { .. })
        );
        let payload = self.runs_natively(reader)
            && self.instances[reader].template
                == self.index.runtime_template(Runtime::ReadPromise.name())?;
        let (plan, reason) = if primitive || payload {
            (Settlement::Direct(input.ty), Ty::BOTTOM)
        } else {
            self.adoption(reader, input.ty, offset, Adoption::Resolve)?
        };
        let promise = match plan {
            Settlement::Thenable(target) => {
                self.generated_calls.by_body[reader].insert(key, target);
                self.apply_generated(
                    (reader, site),
                    Runtime::AssimilateThenable,
                    target,
                    &[input],
                )
            }
            _ => {
                self.generated_calls.by_body[reader].remove(&key);
                if matches!(plan, Settlement::Direct(_)) {
                    return Ok((input.ty, input.origin));
                }
                input.origin
            }
        };
        let thrown = self.instances[reader].throw_loc;
        self.write_reason(thrown, reason);
        let rejection = self.project(reader, expr, promise, Selector::Rejected);
        self.facts.write_origin(thrown, rejection);
        Ok((
            plan.value(),
            self.project(reader, expr, promise, Selector::Fulfilled),
        ))
    }

    pub(super) fn eval_await(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        operand: &'h Expr,
        byte_offset: u32,
    ) -> Result<Ty> {
        let raw = self.eval_expr(s, operand)?;
        let (plan, reason) = self.adoption(s.inst, raw, byte_offset, Adoption::Observe)?;
        self.raise_type(reason);
        if let Settlement::Thenable(target) = plan {
            self.record_coercion(s.inst, operand, raw, Ty::DYNAMIC);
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

    pub(super) fn awaited_type(&mut self, inst: InstanceId, ty: Ty) -> Ty {
        match self.types.kind(ty) {
            TyKind::Promise(value, _) => self.awaited_type(inst, value),
            TyKind::Cell {
                loc,
                kind: CellKind::Promise,
            } => {
                let value = self.facts.read_storage(inst, loc).1;
                self.awaited_type(inst, value)
            }
            TyKind::Union(_) => self
                .try_map_children(ty, |solver, child| {
                    let value = solver.awaited_type(inst, child);
                    (value != Ty::BOTTOM).then_some(value).ok_or(())
                })
                .unwrap_or(Ty::BOTTOM),
            _ => ty,
        }
    }
}
