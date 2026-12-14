//! Resolve guest promise handlers and timer callbacks.
use super::*;

enum ThenMember {
    Method(ClassInstId, TemplateId),
    Field(Ty),
}

enum ThenLookup {
    None,
    Static(ThenMember),
    Dynamic,
}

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
        let TyKind::Promise(fulfilled, _) = self.types.kind(declared) else {
            return None;
        };
        if self.types.is_open(fulfilled) || !self.types.is_promise_ty(value) {
            return None;
        }
        let reason = self.promise_reason(reader, value);
        let actual = self.awaited_type(reader, value);
        let fulfilled = self.declared_storage(Some(reader), fulfilled, actual);
        Some(self.types.promise_rejecting(fulfilled, reason))
    }

    pub(super) fn promise_reason(&mut self, reader: InstanceId, ty: Ty) -> Ty {
        match self.types.kind(ty) {
            TyKind::Promise(_, reason) => reason,
            TyKind::Cell {
                loc,
                kind: CellKind::Promise,
            } => {
                let rejected = self.rejection_location(loc);
                self.read_loc(rejected, reader)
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
                    pending.push(self.read_loc(loc, reader));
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
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        method: crate::source::StaticMethod,
        args: &'h [Expr],
    ) -> Result<Ty> {
        use crate::source::{Settlement, StaticMethod::*};
        let args_ty = self.eval_args(s, args)?;
        let first = args_ty.first().copied().unwrap_or(Ty::VOID);
        let (settled, reason) = match method {
            Resolve => (
                self.awaited_type(s.inst, first),
                self.promise_reason(s.inst, first),
            ),
            Reject => {
                if let Some(value) = args.first() {
                    self.record_throw(s, value, first)?;
                }
                (Ty::NEVER, self.caught_reason(first).unwrap_or(first))
            }
            Combine(combinator, _) => {
                let source = self.resolve_cell_read(s.inst, first);
                let element = match args {
                    [Expr::Array(items, _)] if items.is_empty() => Ty::VOID,
                    [_] if source == Ty::BOTTOM => return Ok(Ty::BOTTOM),
                    [operand] => self
                        .iterated_element_of(s.inst, source, operand)?
                        .unwrap_or(Ty::OPEN),
                    _ => Ty::OPEN,
                };
                // Collection cursors deliver boxed promises. Their payload is available only after adoption.
                let element = if !self.types.is_promise_ty(element) {
                    element
                } else if self.collection_kind(source).is_some() {
                    Ty::DYNAMIC
                } else {
                    self.resolve_cell_read(s.inst, element)
                };
                let present = self.types.strip_nullish(element).0;
                let (settlement, reason) = match self.lookup_then(s, present, 0)? {
                    ThenLookup::None => {
                        let value = self.awaited_type(s.inst, element);
                        let value = match value {
                            Ty::BOTTOM => return Ok(Ty::BOTTOM),
                            Ty::NEVER => Ty::VOID,
                            other => other,
                        };
                        (
                            Settlement::Direct(value),
                            self.promise_reason(s.inst, element),
                        )
                    }
                    _ => {
                        self.make_dynamic(element);
                        let target = self.runtime_instance(
                            Runtime::AssimilateThenable,
                            Some(s.inst),
                            [],
                            None,
                        )?;
                        (Settlement::Thenable(target), Ty::BOXED_REASON)
                    }
                };
                self.record_site(
                    s.inst,
                    expr,
                    SiteResolution::Static(Combine(combinator, settlement)),
                );
                let value = settlement.value();
                match combinator {
                    perry_mir::Combinator::All => (self.types.array(value), reason),
                    perry_mir::Combinator::Race => (value, reason),
                }
            }
            PerformanceNow => return Ok(Ty::NUMBER),
            Unsupported(_) => return Ok(Ty::OPEN),
        };
        Ok(self.types.promise_rejecting(settled, reason))
    }

    pub(super) fn apply_promise_handle_call(
        &mut self,
        s: &mut EvalState<'h>,
        ident: FuncIdentity,
        arg_tys: &[Ty],
        args: Option<&'h [Expr]>,
        byte_offset: u32,
    ) -> Result<bool> {
        let view = self.index.view(ident.template);
        match view.kind {
            TemplateKind::Settler {
                kind: perry_mir::SettleKind::Fulfill,
                site,
                ..
            } => {
                if let Some(&arg0) = arg_tys.first()
                    && self.types.is_promise_ty(arg0)
                {
                    return Err(self.annotate_expr_error(
                        s,
                        Diagnostic::unsupported(
                            "resolving a Promise with another Promise is not supported yet",
                        ),
                        byte_offset,
                    ));
                }
                let value_loc = SiteEntry::promise(&self.inst_sites, ident.capture_owner, site)?;
                let val = arg_tys.first().copied().unwrap_or(Ty::VOID);
                if val != Ty::BOTTOM {
                    let val = self.escaping_type(s.inst, val);
                    let norm = self.types.normalize_for_storage(self.ctx, self.decls, val);
                    self.write_loc(value_loc, norm);
                    if let Some(arg0_expr) = args.and_then(|a| a.first()) {
                        let cur = self.read_loc(value_loc, s.inst);
                        self.record_coercion(s.inst, arg0_expr, val, cur);
                    }
                }
                Ok(true)
            }
            TemplateKind::Settler {
                kind: perry_mir::SettleKind::Reject,
                site,
                ..
            } => {
                let reason = arg_tys.first().copied().unwrap_or(Ty::VOID);
                self.reject_handle(s.inst, ident, site, reason)?;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    pub(super) fn reject_handle(
        &mut self,
        reader: InstanceId,
        handle: FuncIdentity,
        site: crate::engine::types::ExprIdx,
        reason: Ty,
    ) -> Result<Option<Ty>> {
        let payload = self.exception_payload(reader, reason);
        let reason = self.caught_reason(reason).unwrap_or(reason);
        let value = SiteEntry::promise(&self.inst_sites, handle.capture_owner, site)?;
        self.reject_cell(value, reason);
        Ok(payload)
    }

    fn resolve_callback_call(
        &mut self,
        s: &mut EvalState<'h>,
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
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        args: &'h [Expr],
        type_args: &'h [HirType],
        byte_offset: u32,
    ) -> Result<Ty> {
        let (value_loc, settlers) = self.settlement(s.inst, expr)?;
        if !type_args.is_empty() {
            let targs = self.eval_type_args(s.inst, type_args);
            if let Some(&ta) = targs.first() {
                self.constrain_promise_loc(value_loc, ta);
            }
        }
        let handles = self.settlement_arguments(settlers);
        let Some((exec_expr, tail)) = args.split_first() else {
            return Err(self.annotate_expr_error(
                s,
                diag!(
                    codes::TYPE_MISMATCH,
                    "new Promise requires an executor function"
                ),
                byte_offset,
            ));
        };
        let exec_ty = self.eval_expr(s, exec_expr)?;
        for extra in tail {
            self.eval_expr(s, extra)?;
        }
        let promise_cell = self.types.cell(value_loc, CellKind::Promise);
        if exec_ty == Ty::BOTTOM {
            return Ok(promise_cell);
        }
        if let Some((executor, _)) =
            self.resolve_callback_call(s, exec_ty, None, &handles, byte_offset)?
        {
            self.record_executor(s.inst, expr, value_loc, executor, settlers)?;
        }
        Ok(promise_cell)
    }

    fn settlement(&mut self, inst: InstanceId, expr: &Expr) -> Result<(LocId, [FuncIdentity; 2])> {
        let settlers = self
            .index
            .expressions
            .index(expr)
            .and_then(|i| self.index.settlers.get(i))
            .ok_or_else(|| Diagnostic::internal("missing promise settlement site"))?;
        let (entry, value_loc, _) = self.storage_site(inst, expr, CellKind::Promise)?;
        entry.resolution.get_or_insert(SiteResolution::Promise {
            value_loc,
            plan: PromisePlan::PendingExecutor,
        });
        Ok((
            value_loc,
            settlers.map(|template| FuncIdentity {
                template,
                capture_owner: CaptureOwner::Instance(inst),
            }),
        ))
    }

    fn settlement_arguments(&mut self, settlers: [FuncIdentity; 2]) -> [Ty; 2] {
        settlers.map(|identity| {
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
        settlers: [FuncIdentity; 2],
    ) -> Result<()> {
        let reason = self.call_throws(inst, call);
        self.reject_cell(value_loc, reason);
        let arity = match call.callee() {
            Some(FunctionTarget::Direct(target) | FunctionTarget::Closure(target)) => {
                let view = self.index.view(self.instances[target].template);
                if view.params.iter().any(|p| p.is_rest) {
                    2
                } else {
                    view.params.len()
                }
            }
            Some(FunctionTarget::Dispatcher(_) | FunctionTarget::Boxed) => 2,
            None => 0,
        };
        let handles = [
            (arity >= 1).then_some(settlers[0]),
            (arity >= 2).then_some(settlers[1]),
        ];
        self.set_promise_plan(
            inst,
            expr,
            PromisePlan::Invoke(PromiseExecutor { call, handles }),
        )
    }

    fn set_promise_plan(&mut self, inst: InstanceId, expr: &Expr, next: PromisePlan) -> Result<()> {
        let (_, value_loc, _) = self.storage_site(inst, expr, CellKind::Promise)?;
        self.record_site(
            inst,
            expr,
            SiteResolution::Promise {
                value_loc,
                plan: next,
            },
        );
        Ok(())
    }

    fn clear_await_thenable(&mut self, inst: InstanceId, expr: &'h Expr) {
        if let Some(site) = self.index.expressions.index(expr)
            && let Some(entry) = self.inst_sites[inst].get_mut(site)
            && let Some(SiteResolution::Promise { plan, .. }) = &mut entry.resolution
        {
            *plan = PromisePlan::AwaitValue;
        }
    }

    fn lookup_then(&mut self, s: &EvalState<'h>, ty: Ty, byte_offset: u32) -> Result<ThenLookup> {
        if matches!(self.types.kind(ty), TyKind::Union(_)) {
            for alt in self.types.alternatives(&ty).to_vec() {
                if !matches!(self.lookup_then(s, alt, byte_offset)?, ThenLookup::None) {
                    return Ok(ThenLookup::Dynamic);
                }
            }
            return Ok(ThenLookup::None);
        }
        if self.types.is_promise_ty(ty) || !self.may_be_object(ty) {
            return Ok(ThenLookup::None);
        }
        let written = self.dynamic_source(s.inst, DynamicSource::ThenWrite);
        if ty == Ty::DYNAMIC || self.types.is_open(ty) {
            return Ok(ThenLookup::Dynamic);
        }
        let missing = if written {
            ThenLookup::Dynamic
        } else {
            ThenLookup::None
        };
        if let Some(class) = self.resolve_class_inst(s.inst, ty, byte_offset)? {
            let cid = self.class_insts[class].class;
            if written
                || self
                    .index
                    .prototype_member(cid, "then", MemberKind::Getter)
                    .is_some()
            {
                return Ok(ThenLookup::Dynamic);
            }
            if let Some(method) = self.index.prototype_member(cid, "then", MemberKind::Method) {
                return Ok(ThenLookup::Static(ThenMember::Method(class, method)));
            }
            if let Some(loc) = self.class_field_loc(class, "then") {
                let field_ty = self.read_loc(loc, s.inst);
                return Ok(self.classify_then_field(field_ty, false));
            }
            return Ok(ThenLookup::None);
        }
        if let Some(props) = self.object_props_of(ty) {
            if written {
                return Ok(ThenLookup::Dynamic);
            }
            if let Some(prop) = props
                .into_iter()
                .find(|prop| self.types.name_str(prop.name) == "then")
            {
                return Ok(self.classify_then_field(prop.ty, prop.optional));
            }
            return Ok(ThenLookup::None);
        }
        match self.types.kind(ty) {
            TyKind::Cell {
                kind: CellKind::Dict,
                loc,
            } => {
                let value_ty = self.read_loc(loc, s.inst);
                Ok(if written {
                    ThenLookup::Dynamic
                } else {
                    self.classify_then_field(value_ty, true)
                })
            }
            TyKind::Func(_)
            | TyKind::Array(_)
            | TyKind::Tuple(_)
            | TyKind::ClassConstructor(_)
            | TyKind::Cell {
                kind: CellKind::Array | CellKind::LocalArray,
                ..
            } => Ok(missing),
            _ => Ok(ThenLookup::None),
        }
    }

    fn classify_then_field(&self, field_ty: Ty, optional: bool) -> ThenLookup {
        if self.types.is_open(field_ty) || field_ty == Ty::DYNAMIC {
            ThenLookup::Dynamic
        } else if !self.types.has_func(field_ty) {
            ThenLookup::None
        } else if optional || !self.types.is_function_set(field_ty) {
            ThenLookup::Dynamic
        } else {
            ThenLookup::Static(ThenMember::Field(field_ty))
        }
    }

    fn settlement_needs_assimilation(
        &mut self,
        s: &EvalState<'h>,
        value: LocId,
        byte_offset: u32,
    ) -> Result<bool> {
        let settled = self.read_loc(value, s.inst);
        Ok(self.types.is_promise_ty(settled)
            || !matches!(self.lookup_then(s, settled, byte_offset)?, ThenLookup::None))
    }

    fn eval_dynamic_await_thenable(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        operand: &'h Expr,
        raw: Ty,
        ty: Ty,
    ) -> Result<Ty> {
        self.raise_type(Ty::BOXED_REASON);
        self.make_dynamic(ty);
        self.record_coercion(s.inst, operand, raw, Ty::DYNAMIC);
        let target = self.runtime_instance(Runtime::AssimilateThenable, Some(s.inst), [], None)?;
        self.set_promise_plan(s.inst, expr, PromisePlan::DynamicAwait(target))?;
        Ok(Ty::DYNAMIC)
    }

    pub(super) fn eval_await(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        operand: &'h Expr,
        byte_offset: u32,
    ) -> Result<Ty> {
        let raw = self.eval_expr(s, operand)?;
        let reason = self.promise_reason(s.inst, raw);
        self.raise_type(reason);
        let ty = self.resolve_cell_read(s.inst, raw);
        if ty == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        let (stripped, abs) = self.types.strip_nullish(ty);
        let then_member = match self.lookup_then(s, stripped, byte_offset)? {
            ThenLookup::None => {
                self.clear_await_thenable(s.inst, expr);
                return Ok(self.awaited_type(s.inst, ty));
            }
            ThenLookup::Dynamic if self.types.is_promise_ty(stripped) => {
                return Err(self.annotate_expr_error(
                    s,
                    Diagnostic::unsupported(
                        "awaiting a union that may be a thenable is not supported yet",
                    ),
                    byte_offset,
                ));
            }
            ThenLookup::Static(member) if abs.is_none() => member,
            _ => return self.eval_dynamic_await_thenable(s, expr, operand, raw, ty),
        };
        let (value_loc, settlers) = self.settlement(s.inst, expr)?;
        if self.settlement_needs_assimilation(s, value_loc, byte_offset)? {
            return self.eval_dynamic_await_thenable(s, expr, operand, raw, ty);
        }
        let handles = self.settlement_arguments(settlers);
        let call = match then_member {
            ThenMember::Method(class, method_tid) => {
                let target = self.request_instance(
                    InstanceReq::new(method_tid, &handles, Some(s.inst))
                        .receiver(Some(Receiver::Class(class)))
                        .at(byte_offset),
                )?;
                Some(CallTarget::Method(FunctionTarget::Direct(target)))
            }
            ThenMember::Field(then_ty) => self
                .resolve_callback_call(s, then_ty, Some(stripped), &handles, byte_offset)?
                .map(|(call, _)| call),
        };
        if self.settlement_needs_assimilation(s, value_loc, byte_offset)? {
            return self.eval_dynamic_await_thenable(s, expr, operand, raw, ty);
        }
        if let Some(call) = call {
            self.record_executor(s.inst, expr, value_loc, call, settlers)?;
        }
        let promise_cell = self.types.cell(value_loc, CellKind::Promise);
        let reason = self.promise_reason(s.inst, promise_cell);
        self.raise_type(reason);
        Ok(self.awaited_type(s.inst, promise_cell))
    }

    pub(super) fn eval_promise_reaction(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        promise_ty: Ty,
        name: &str,
        args: &'h [Expr],
        byte_offset: u32,
    ) -> Result<Ty> {
        let kind = match name {
            "then" => ReactionKind::Then,
            "catch" => ReactionKind::Catch,
            _ => ReactionKind::Finally,
        };
        let inner_raw = self.awaited_type(s.inst, promise_ty);
        let incoming_reason = self.promise_reason(s.inst, promise_ty);
        let (fulfilled_expr, rejected_expr) = match kind {
            ReactionKind::Then => (args.first(), args.get(1)),
            ReactionKind::Catch => (None, args.first()),
            ReactionKind::Finally => (args.first(), None),
        };
        let f_ty = match fulfilled_expr {
            Some(e) => Some(self.eval_expr(s, e)?),
            None => None,
        };
        let g_ty = match rejected_expr {
            Some(e) => Some(self.eval_expr(s, e)?),
            None => None,
        };
        let extra_start = match kind {
            ReactionKind::Then => 2,
            ReactionKind::Catch | ReactionKind::Finally => 1,
        };
        for extra in args.get(extra_start..).unwrap_or(&[]) {
            self.eval_expr(s, extra)?;
        }
        if f_ty == Some(Ty::BOTTOM) || g_ty == Some(Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let is_handler =
            |ty: Ty| ty == Ty::DYNAMIC || self.types.has_func(ty) || self.types.is_open(ty);
        let f_present = f_ty.filter(|&t| is_handler(t));
        let g_present = g_ty.filter(|&t| is_handler(t));
        if g_ty.is_some_and(|ty| self.types.is_open(ty) || ty == Ty::DYNAMIC) {
            self.observe_exception(incoming_reason);
        }

        let mut reason = if g_present.is_some_and(|ty| {
            self.types
                .alternatives(&ty)
                .iter()
                .all(|&member| matches!(self.types.kind(member), TyKind::Func(_)))
        }) {
            Ty::BOTTOM
        } else {
            incoming_reason
        };
        // A callback that ignores its parameter can be resolved before the promise settles.
        let fulfilled_args = if kind == ReactionKind::Finally {
            Some(&[][..])
        } else if inner_raw != Ty::BOTTOM {
            Some(std::slice::from_ref(&inner_raw))
        } else {
            f_present
                .filter(|ty| {
                    self.types
                        .func_members(ty)
                        .all(|id| self.index.view(id.template).input_arity() == 0)
                })
                .map(|_| &[][..])
        };
        let caught = g_present.map(|_| self.types.caught_value(incoming_reason));
        let mut assimilate = None;
        let mut handler = |callback: Option<Ty>, inputs: Option<&[Ty]>| -> Result<_> {
            if let Some(ty) = callback {
                self.mark_escaping_env(ty);
                if let Some(args) = inputs
                    && let Some((call, result)) =
                        self.resolve_callback_call(s, ty, None, args, byte_offset)?
                {
                    let thrown = self.call_throws(s.inst, call);
                    let adopted = if result == Ty::DYNAMIC {
                        assimilate = Some(self.runtime_instance(
                            Runtime::AssimilateThenable,
                            Some(s.inst),
                            [],
                            None,
                        )?);
                        Ty::BOXED_REASON
                    } else {
                        self.promise_reason(s.inst, result)
                    };
                    reason = self.types.join_reasons(reason, thrown);
                    reason = self.types.join_reasons(reason, adopted);
                    return Ok((Some((call, ty)), self.awaited_type(s.inst, result)));
                }
            }
            Ok((None, Ty::BOTTOM))
        };
        let (on_fulfilled, f_ret) = handler(f_present, fulfilled_args)?;
        let (on_rejected, g_ret) = handler(g_present, Some(caught.as_slice()))?;

        let ret_settled = if kind == ReactionKind::Finally {
            inner_raw
        } else {
            let fulfilled = match f_present {
                None => inner_raw,
                Some(ty) if self.types.strip_nullish(ty).1.is_some() => {
                    self.types.join(inner_raw, f_ret)
                }
                Some(_) => f_ret,
            };
            self.types.join(fulfilled, g_ret)
        };

        let helper = self.helpers.reactions.insert(PromiseReaction {
            kind,
            promise_ty,
            inner_ty: inner_raw,
            on_fulfilled,
            on_rejected,
            assimilate,
            ret_ty: ret_settled,
        });
        let (site, result, cell) = self.storage_site(s.inst, expr, CellKind::Promise)?;
        site.resolution = Some(SiteResolution::PromiseReaction { result, helper });
        self.reject_cell(result, reason);
        self.write_loc(result, ret_settled);
        Ok(cell)
    }

    pub(super) fn eval_timer_start(
        &mut self,
        s: &mut EvalState<'h>,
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
        s: &mut EvalState<'h>,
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
                let value = self.read_loc(loc, inst);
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

    pub(super) fn constrain_promise_loc(&mut self, loc: LocId, expected: Ty) {
        if self.types.is_open(expected) {
            return;
        }
        self.facts.declare(loc, expected);
    }
}
