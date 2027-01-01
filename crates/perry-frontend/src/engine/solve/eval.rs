//! Statement, instance, local-slot, cell, and finalization logic for solver instances.
use super::*;
use crate::completion::FALLTHROUGH;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn callee_throws(&mut self, reader: InstanceId, target: InstanceId) -> Ty {
        self.read_slot(reader, self.instances[target].throw_loc)
    }

    fn sync_throws(&mut self, reader: InstanceId, target: InstanceId) -> Ty {
        if self.index.view(self.instances[target].template).is_async {
            Ty::BOTTOM
        } else {
            self.callee_throws(reader, target)
        }
    }

    pub(super) fn call_throws(&mut self, reader: InstanceId, call: CallTarget) -> Ty {
        self.resolve_call(
            call,
            Ty::BOTTOM,
            |solver, target| solver.sync_throws(reader, target),
            |solver, reason, arm| solver.types.join_reasons(reason, arm),
            |_| Ty::BOXED_REASON,
        )
        .unwrap_or_else(|| self.types.native(Home::ErrorPrototype))
    }

    pub(super) fn caught_reason(&mut self, value: Ty) -> Option<Ty> {
        if let TyKind::Union(members) = self.types.kind(value) {
            let mut found = false;
            let mut joined = Ty::BOTTOM;
            for id in self.types.items(members) {
                let ty = self.types[id];
                let reason = self.types.caught_reason(ty);
                found |= reason.is_some();
                joined = self.types.join_reasons(joined, reason.unwrap_or(ty));
            }
            return found.then_some(joined);
        }
        self.types.caught_reason(value)
    }

    pub(super) fn write_reason(&mut self, loc: LocId, reason: Ty) {
        let reason = self.types.join_reasons(self.held(loc), reason);
        if reason == Ty::OPEN {
            self.observe_exception(reason);
        }
        self.facts.set(loc, reason);
    }

    pub(super) fn raise_type(&mut self, reason: Ty) {
        self.raised = self.types.join_reasons(self.raised, reason);
        if self.raised == Ty::OPEN {
            self.observe_exception(self.raised);
        }
    }

    pub(super) fn evaluate_reader(&mut self, reader: InstanceId) -> Result<()> {
        if self.inst_superseded.contains(reader.index()) {
            return Ok(());
        }
        self.facts.acknowledge(reader);
        self.reading(reader, None, |solver| {
            solver.evaluate_instance(reader)?;
            solver.guards.clear();
            solver.operands.clear();
            solver.box_outgrown();
            solver.sync();
            Ok(())
        })
    }

    pub(super) fn evaluate_instance(&mut self, inst_id: InstanceId) -> Result<()> {
        debug_assert_eq!(self.raised, Ty::BOTTOM);
        self.evaluate_body(inst_id)?;
        let reason = std::mem::replace(&mut self.raised, Ty::BOTTOM);
        let throw = self.instances[inst_id].throw_loc;
        self.write_reason(throw, reason);
        if self.instances[inst_id].invocation.boxed() {
            self.make_dynamic(self.held(self.instances[inst_id].return_loc));
        }
        if self.instances[inst_id].is_witness {
            self.plan_decoded(inst_id, self.held(self.instances[inst_id].return_loc))?;
        }
        if self.instances[inst_id].is_witness
            || self.instances[inst_id].invocation.boxed()
            || self.instances[inst_id].template == TemplateId::INIT
        {
            let escaping = self.held(self.instances[inst_id].throw_loc);
            self.observe_exception(escaping);
        }
        Ok(())
    }

    fn evaluate_body(&mut self, inst_id: InstanceId) -> Result<()> {
        let inst = &self.instances[inst_id];
        let (template, receiver, return_loc, declared_result, args_ty) = (
            inst.template,
            inst.receiver,
            inst.return_loc,
            inst.declared_result,
            inst.args,
        );
        let view = self.index.view(template);
        if let TemplateKind::Settler { kind, site, .. } = view.kind {
            let arg = self
                .types
                .tuple_slice(args_ty)
                .first()
                .copied()
                .unwrap_or(Ty::VOID);
            let promise = SiteEntry::promise(&self.inst_sites, inst.capture_owner, site)?;
            let body = match kind {
                perry_mir::SettleKind::Reject => {
                    let payload = self.exception_payload(inst_id, arg);
                    let reason = self.caught_reason(arg).unwrap_or(arg);
                    self.settle_promise(promise, Ty::BOTTOM, reason);
                    Settler::Reject(payload)
                }
                perry_mir::SettleKind::Fulfill => {
                    // assimilateThenable has already performed Get(value, "then").
                    let (plan, reason) = if let Some(owner) = inst.capture_owner.instance()
                        && self.runs_natively(owner)
                        && self.instances[owner].template
                            == self
                                .index
                                .runtime_template(Runtime::AssimilateThenable.name())?
                    {
                        (crate::engine::statics::Settlement::Direct(arg), Ty::BOTTOM)
                    } else {
                        self.adoption(inst_id, arg, crate::engine::statics::Adoption::Resolve)?
                    };
                    let payload = plan.value();
                    self.share_slot(payload);
                    let value = self.types.normalize_for_storage(payload);
                    self.settle_promise(promise, value, reason);
                    Settler::Resolve(plan)
                }
            };
            if let Settler::Resolve(crate::engine::statics::Settlement::Thenable(target)) = body {
                self.link_call((inst_id, Some(site)), target, &Inputs::of(None));
            }
            let entry = self.inst_sites[inst_id].entry(site).or_default();
            if entry.settler() != Some(body) {
                entry.resolution = Some(SiteResolution::Settle(body));
                self.facts.mark(Fact::Effects(inst_id));
            }
            return Ok(());
        }
        // A generator resumes at its yield with the argument to Generator.throw.
        if view.generator_controls.is_some() {
            self.facts.observe(Observation::ThrownSymbol);
        }
        if let TemplateKind::Builtin(builtin) = view.kind {
            if !self.facts.observed(inst_id, Observation::BoxedCall) {
                return Ok(());
            }
            if matches!(
                builtin.action,
                perry_input::builtin::BoxedBuiltin::StringIterator
                    | perry_input::builtin::BoxedBuiltin::Numeric(_)
            ) {
                self.reflective_call(inst_id, Runtime::ToPrimitive, None)?;
            }
            return Ok(());
        }
        let mut s = EvalState::new(inst_id, receiver);

        for (p_idx, param) in view.params.iter().enumerate() {
            if let Some(local) = self.index.local_idx(param.id)
                && self.index.local(local).observes_exception()
                && let Some(&ty) = self.types.tuple_slice(args_ty).get(p_idx)
                && let Some(reason) = self.caught_reason(ty)
            {
                self.observe_exception(reason);
            }
        }

        if let TemplateKind::FieldInitializers(owner) = view.kind {
            let Some(Receiver::Class(id)) = receiver else {
                return Err(Diagnostic::internal(
                    "field initializer needs its class receiver",
                ));
            };
            for field in &self.index.class(owner).declaration.fields {
                let Some(init) = &field.init else { continue };
                let declared = self.declared_type(self.class_insts[id].ty);
                let declared = builtins::property_type(self.types, declared, &field.name)
                    .and_then(|declared| self.types.literal_context(declared));
                let ty = self.eval_expected(&mut s, init, declared)?;
                self.share_slot(ty);
                self.place(ty)?;
                let dest = self.write_class_field(inst_id, id, &field.name, ty);
                self.record_coercion(inst_id, ty, dest);
            }
            return Ok(());
        }

        let falls_through = self.eval_stmts(&mut s, view.body)? & FALLTHROUGH != 0;
        if s.local_changed {
            self.enqueue(inst_id);
        }
        if s.deferred {
            return Ok(());
        }

        if template == TemplateId::INIT
            || matches!(
                view.kind,
                TemplateKind::ClassConstructor(_)
                    | TemplateKind::ClassMember(_, MemberKind::Setter)
            )
        {
            self.write_loc(return_loc, Ty::VOID);
            return Ok(());
        }
        let returned = match (s.has_return_value, falls_through) {
            (true, true) => self.types.join(s.returned, Ty::VOID),
            (true, false) => s.returned,
            (false, true) => Ty::VOID,
            (false, false) => Ty::NEVER,
        };
        if let Some(declared) = declared_result {
            let preserve = !self.instances[inst_id].invocation.boxed();
            if view.is_async
                && let Some(Layout::Promise(value, _)) = self.types.layout(declared)
            {
                let payload = if !self.fixes_slot(value)
                    || (preserve && !self.instances[inst_id].is_witness)
                {
                    self.stored_layout(value, returned)
                } else {
                    value
                };
                self.settle_async(inst_id, payload);
                return Ok(());
            }
            let result = if !s.has_return_value && !falls_through {
                Ty::NEVER
            } else if preserve {
                self.stored_layout(declared, returned)
            } else {
                declared
            };
            self.write_loc(return_loc, result);
        } else {
            let result_ty = returned;
            self.instances[inst_id].partial_record_result = (self.types.is_open(result_ty)
                && matches!(
                    self.types.layout(result_ty),
                    Some(Layout::Record(_) | Layout::Dictionary(_))
                ))
            .then_some(result_ty);
            if view.is_async {
                self.settle_async(inst_id, returned);
                return Ok(());
            }
            if !self.types.is_open(result_ty) {
                self.write_loc(return_loc, result_ty);
            }
        }
        Ok(())
    }

    fn settle_async(&mut self, inst: InstanceId, payload: Ty) {
        let reason = self.callee_throws(inst, inst);
        let promise = self.types.promise_rejecting(payload, reason);
        self.write_loc(self.instances[inst].return_loc, promise);
    }

    pub(super) fn local_location(&self, inst: InstanceId, local: LocalIdx) -> Option<LocId> {
        location(
            CaptureOwner::Instance(inst),
            &self.instances,
            self.index.local(local).address,
            self.collapsed_locals[local],
        )
    }

    pub(super) fn read_local_value(&mut self, inst: InstanceId, local: LocalIdx) -> Option<Ty> {
        let loc = self.local_location(inst, local)?;
        Some(if self.index.local(local).shared() {
            self.read_slot(inst, loc)
        } else {
            self.held(loc)
        })
    }

    pub(super) fn write_local_value(
        &mut self,
        s: &mut EvalState,
        local: LocalIdx,
        value: Ty,
    ) -> Result<()> {
        let info = self.index.local(local);
        if let Some(loc) = self.collapsed_locals[local] {
            self.write_loc(loc, value);
        }
        let loc = self.local_location(s.inst, local).ok_or_else(|| {
            perry_wit_diagnostics::internal!("missing storage for local {}", info.id)
        })?;
        if info.shared() {
            self.write_loc(loc, value);
        } else {
            let before = self.held(loc);
            let value = self.realize(before, value);
            self.facts.join(self.types, loc, value);
            self.share_slot(self.held(loc));
            s.local_changed |= self.held(loc) != before;
        }
        Ok(())
    }

    pub(super) fn push_values(&mut self, inst: InstanceId, target: Ty, types: &[Ty]) -> bool {
        let pushed = self.infer_element_write(target, types);
        self.coerce_array_write(inst, target, types);
        pushed
    }

    /// Infer the element constraint of an indexed write or of appending values.
    /// The evaluated operation publishes its reference payload separately.
    pub(super) fn infer_element_write(&mut self, receiver: Ty, values: &[Ty]) -> bool {
        let mut constrained = false;
        for &value in values {
            constrained |= self.push_element(receiver, value);
        }
        constrained
    }

    pub(super) fn append_slot(&mut self, inst: InstanceId, array: &Expr, item: &Expr) {
        let base = self.operand(array);
        let value = self.operand(item);
        self.push_values(inst, base, &[value]);
        let edit = (Change::Value, Property::Element);
        let site = self.index.expressions.index(item);
        self.edit((inst, site), (array, base), edit, Some((item, value)));
    }

    pub(super) fn settled(&self, ty: Ty) -> Ty {
        let pending = (self.types.alternatives(ty).iter())
            .any(|&arm| self.types.kind(arm) == TyKind::Layout(Layout::Array(Ty::BOTTOM)));
        if pending { Ty::BOTTOM } else { ty }
    }

    pub(super) fn site_mut(&mut self, inst: InstanceId, expr: &Expr) -> Result<&mut SiteEntry> {
        let site = self
            .index
            .expressions
            .index(expr)
            .ok_or_else(|| Diagnostic::internal("operand missing from lexical site index"))?;
        Ok(self.inst_sites[inst].entry(site).or_default())
    }

    fn select(&mut self, inst: InstanceId, expr: &Expr, selected: Option<usize>) {
        let index = self
            .index
            .expressions
            .index(expr)
            .and_then(|i| self.index.expressions.controls.get(&i));
        if let Some(&index) = index {
            self.inst_sites[inst].entry(index).or_default().resolution =
                selected.map(SiteResolution::Selected);
        }
    }

    pub(super) fn record_site(&mut self, inst: InstanceId, expr: &Expr, res: SiteResolution) {
        for call in res.immediate_calls() {
            let reason = self.call_throws(inst, call);
            self.raise_type(reason);
        }
        if let SiteResolution::Call(call) = res
            && let Some(FunctionTarget::Direct(callee) | FunctionTarget::Closure(callee)) =
                call.callee()
        {
            self.convert_rest(inst, expr, callee);
        }
        if let SiteResolution::ClassNew(mut id) = res {
            loop {
                for target in self.class_insts[id].constructor_calls() {
                    let reason = self.call_throws(inst, CallTarget::Method(target));
                    self.raise_type(reason);
                }
                let Some(parent) = self.class_insts[id].parent else {
                    break;
                };
                id = parent;
            }
        }
        if matches!(
            res,
            SiteResolution::DynamicMember | SiteResolution::NullishReceiver
        ) {
            self.raise_type(Ty::BOXED_REASON);
        }
        let Some(site) = self.index.expressions.index(expr) else {
            panic!("a resolved expression outside the lexical site index");
        };
        self.inst_sites[inst].entry(site).or_default().resolution = Some(res);
    }

    fn convert_rest(&mut self, reader: InstanceId, site: &Expr, callee: InstanceId) {
        let instance = &self.instances[callee];
        let params = self.index.view(instance.template).source_params();
        let rest = (instance.activation.locations().zip(params).enumerate())
            .find_map(|(position, (slot, param))| param.is_rest.then_some((position, slot)));
        let Some(((position, slot), call)) = rest.zip(crate::source::SourceCall::of(site)) else {
            return;
        };
        let array = self.read_slot(reader, slot);
        let Some(Layout::Array(element)) = self.types.layout(array) else {
            return;
        };
        let mut expanded = false;
        for (i, (value, mode)) in call.args.inputs().enumerate() {
            if mode != crate::source::ArgumentMode::Single {
                expanded = true;
            } else if expanded || i >= position {
                self.record_coercion(reader, self.operand(value), element);
            }
        }
    }

    pub(super) fn initialize_binding(
        &mut self,
        s: &mut EvalState,
        lidx: LocalIdx,
        init: Option<&'h Expr>,
    ) -> Result<()> {
        let local = self.index.local(lidx);
        let is_inferred = !local.flags.is_explicit();
        let declared = self.declared_local(s.inst, lidx);
        let regex = !is_inferred && self.regex_annotation(declared);
        // A definition in a block or function makes a class each time it runs, which an
        // annotation does not tell apart: the binding holds what it stores.
        let evaluated_class = (self.types.class_of(declared))
            .is_some_and(|class| self.class_declaration(class).is_nested);
        let infer_functions = self.types.annotates_function(declared);
        let needs_context = is_inferred
            || self.types.is_open(declared)
            || infer_functions
            || evaluated_class
            || regex && init.is_some();
        let defer_storage = !needs_context && init.is_some() && !self.fixes_slot(declared);
        if !needs_context && !defer_storage {
            self.write_local_value(s, lidx, declared)?;
        }
        let is_i64_cast = is_inferred
            && self
                .types
                .integer_domain(declared)
                .is_some_and(|domain| domain.bits() == 64);
        if is_i64_cast {
            self.write_local_value(s, lidx, declared)?;
        }

        if local.starts_undefined() {
            self.guards.reset(local.id);
        }
        if let Some(init_expr) = init {
            if needs_context
                && self
                    .index
                    .expressions
                    .object_fields(init_expr)
                    .is_some_and(|mut fields| fields.next().is_none())
            {
                self.complete_value(s.inst, init_expr, Ty::DYNAMIC);
                self.write_local_value(s, lidx, Ty::DYNAMIC)?;
                return Ok(());
            }
            let contextual = !is_inferred || local.flags.contains(LocalFlags::ASSERTED);
            let init_ty = self.eval_expected(s, init_expr, contextual.then_some(declared))?;
            let init_ty = if is_inferred && !local.reassigned() {
                self.literal_type(init_expr).unwrap_or(init_ty)
            } else {
                init_ty
            };
            let keep_declared = !is_i64_cast
                && needs_context
                && (init_ty == Ty::DYNAMIC
                    && (!is_inferred || local.flags.contains(LocalFlags::ASSERTED))
                    && !self.types.annotates_function(declared)
                    || regex && !matches!(self.types.kind(init_ty), TyKind::Regex(_)))
                && !self.types.is_open(declared)
                && !evaluated_class;
            if matches!(
                self.types.layout(init_ty),
                Some(Layout::Function(Callee::Body(_)))
            ) || self.is_tagged_func_union(init_ty, s.inst)
            {
                self.write_local_value(s, lidx, init_ty)?;
            } else if defer_storage || keep_declared {
                let stored = self.stored_layout(declared, init_ty);
                self.write_local_value(s, lidx, stored)?;
            } else if !is_i64_cast && needs_context {
                let stored = if !local.reassigned()
                    && (self.types.widened(init_ty) != init_ty
                        || self.types.alternatives(init_ty).contains(&Ty::SYMBOL))
                {
                    init_ty
                } else if matches!(init_expr, Expr::Undefined) && local.starts_undefined() {
                    Ty::BOTTOM
                } else {
                    self.types.normalize_for_storage(init_ty)
                };
                self.write_local_value(s, lidx, stored)?;
            }
            if let Expr::Array(items, _) = init_expr
                && matches!(self.types.layout(declared), Some(Layout::Tuple(_)))
                && matches!(self.types.layout(init_ty), Some(Layout::Array(_)))
            {
                for (i, item) in (0u32..).zip(items) {
                    if !self
                        .types
                        .may_be_absent(self.operand(item), Absence::Undefined)
                    {
                        let path = crate::narrowing::Path::local(local.id).item(i);
                        self.guards.exclude(path, Absence::Undefined);
                    }
                }
            }
            if let Some(cur) = self.read_local_value(s.inst, lidx) {
                self.record_coercion(s.inst, init_ty, cur);
            }
        }
        Ok(())
    }

    fn eval_stmts(&mut self, s: &mut EvalState, stmts: &'h [Stmt]) -> Result<u8> {
        use crate::completion::*;
        let mut exits = FALLTHROUGH;
        let mut remaining = stmts;
        while exits & FALLTHROUGH != 0
            && let Some((stmt, rest)) = remaining.split_first()
        {
            if let Some((value, _)) = self.index.locals.iterator_result(remaining) {
                self.eval_coerced(s, value, Ty::DYNAMIC)?;
                s.has_return_value = true;
                s.returned = Ty::DYNAMIC;
                exits = sequence(exits, RETURN);
                break;
            }
            if let Some((element, tail)) = self.index.locals.element(remaining) {
                let value = self.eval_expr(s, element.value)?;
                let ty = match element.available {
                    crate::engine::iteration::Availability::Known(true) => value,
                    crate::engine::iteration::Availability::Known(false) => Ty::VOID,
                    crate::engine::iteration::Availability::Test(_) => {
                        let missing = self.missing_element(s, element.value)?;
                        self.types.with_absences(value, missing)
                    }
                };
                if let Some(local) = self.index.local_idx(element.id) {
                    self.write_local_value(s, local, ty)?;
                }
                remaining = tail;
            } else {
                exits = sequence(exits, self.eval_stmt(s, stmt)?);
                remaining = rest;
            }
        }
        Ok(exits)
    }

    fn missing_element(&mut self, s: &mut EvalState, element: &'h Expr) -> Result<Option<Absence>> {
        let Some((source, hir_compat::MemberKey::Computed(index, _))) = hir_compat::member(element)
        else {
            return Ok(Absence::beyond(None, None));
        };
        let source = self.eval_expr(s, source)?;
        let length = match self.types.layout(source) {
            Some(Layout::Tuple(items)) => Some(self.types.ty_slice(items).len()),
            _ => None,
        };
        Ok(Absence::beyond(
            self.index.locals.tuple_position(index),
            length,
        ))
    }

    /// Publishing only the empty branch of a built-in such as pop() can
    /// permanently widen its callers before the element type arrives.
    fn pending_runtime_value(&self, inst: InstanceId, ty: Ty) -> bool {
        ty == Ty::BOTTOM && self.index.in_runtime(self.instances[inst].template)
    }

    fn eval_stmt(&mut self, s: &mut EvalState, stmt: &'h Stmt) -> Result<u8> {
        use crate::completion::*;
        if let Some(body) = self.index.locals.normalized_statements(stmt) {
            return self.eval_stmts(s, body);
        }
        match stmt {
            Stmt::Let {
                id, init, lexical, ..
            } => {
                let Some(lidx) = self.index.local_idx(*id) else {
                    if let Some(init) = init {
                        self.eval_expr(s, init)?;
                    }
                    return Ok(FALLTHROUGH);
                };
                let init = self.index.locals.initializer(*id, init.as_ref());
                if let Some(iteration) = self.index.locals.for_of(Some(stmt)) {
                    let source = iteration.source;
                    let inst = s.inst;
                    let item = self.eval_with(s, source, None, |solver, ty| {
                        let ty = solver.as_list(ty);
                        solver.items_of(inst, ty, source)
                    })?;
                    self.write_local_value(s, lidx, item)?;
                    return Ok(FALLTHROUGH);
                }
                self.initialize_binding(s, lidx, init)?;
                // Repeated var declarations write the existing binding, including across a loop or catch.
                if !lexical
                    && self.index.local(lidx).reassigned()
                    && let Some(site) = init.and_then(|e| self.index.expressions.index(e))
                {
                    self.record_write((s.inst, Some(site)), None, Write::Local(*id));
                    self.guards.invalidate_binding(*id);
                }
            }
            Stmt::Throw(e) => {
                let value = self.eval_expr(s, e)?;
                let reason = self.caught_reason(value).unwrap_or(value);
                self.raise_type(reason);
                self.record_throw(s, e, value)?;
                return Ok(0);
            }
            Stmt::Break => return Ok(BREAK),
            Stmt::Continue => return Ok(CONTINUE),
            Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => return Ok(LABELLED),
            Stmt::Expr(e) if perry_input::builtin::inert(e) => {}
            Stmt::Expr(e) => {
                if self.eval_expr(s, e)? == Ty::NEVER {
                    return Ok(0);
                }
            }
            Stmt::Return(value, _) => {
                s.has_return_value = true;
                let inst = &self.instances[s.inst];
                let annotation = inst.declared_result;
                let declared = match annotation.map(|ty| self.types.kind(ty)) {
                    Some(TyKind::Layout(Layout::Promise(result, _)))
                        if self.index.view(inst.template).is_async =>
                    {
                        Some(result)
                    }
                    _ => annotation,
                };
                let returned = match value {
                    Some(e) => self.eval_expected(s, e, declared)?,
                    None => Ty::VOID,
                };
                let ty = if self.index.view(self.instances[s.inst].template).is_async
                    && let Some(expr) = value
                {
                    self.async_result(s.inst, expr, returned)?
                } else {
                    returned
                };
                if let TemplateKind::ClassConstructor(class) =
                    self.index.view(self.instances[s.inst].template).kind
                {
                    if let Some(expr) = value
                        && !matches!(expr, Expr::This)
                        && self.may_be_object(returned)
                    {
                        self.facts
                            .mark_dynamic(self.index.class(class).identity_template());
                        self.pass_dynamic(s.inst, returned);
                    }
                    return Ok(RETURN);
                }
                if self.pending_runtime_value(s.inst, ty) {
                    s.deferred = true;
                    return Ok(RETURN);
                }
                if self.instances[s.inst].is_witness {
                    self.observe_promise_rejections(std::slice::from_ref(&ty));
                }
                let norm = if matches!(self.types.kind(ty), TyKind::BooleanLiteral(_)) {
                    ty
                } else {
                    self.types.normalize_for_storage(ty)
                };
                s.returned = self.types.join(s.returned, norm);
                self.share_slot(s.returned);
                if value.is_some() {
                    let inst = &self.instances[s.inst];
                    let dst = match declared {
                        _ if inst.invocation.boxed() => Ty::DYNAMIC,
                        Some(declared) if self.types.fixes_layout(declared) => declared,
                        _ => {
                            let async_result = self.index.view(inst.template).is_async;
                            let previous = self.read_slot(s.inst, inst.return_loc);
                            let previous = if async_result {
                                self.awaited_type(previous)
                            } else {
                                previous
                            };
                            self.types.join(previous, s.returned)
                        }
                    };
                    self.record_coercion(s.inst, norm, dst);
                }
                return Ok(RETURN);
            }
            Stmt::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let ty = self.eval_expr(s, condition)?;
                if self.pending_runtime_value(s.inst, ty) {
                    s.deferred = true;
                    return Ok(0);
                }
                let known = self.types.truth(self.ctx, ty);
                self.select(s.inst, condition, known.map(usize::from));
                let otherwise = else_branch.as_deref().unwrap_or(&[]);
                if let Some(truth) = known {
                    return self.eval_stmts(s, if truth { then_branch } else { otherwise });
                }
                let branch = self.guards.branch();
                self.guards.condition(condition, true);
                let then_flow = self.eval_stmts(s, then_branch)?;
                let then_arm = self.guards.other_arm(branch).reaching(then_flow);
                self.guards.condition(condition, false);
                let else_flow = self.eval_stmts(s, otherwise)?;
                let else_arm = self.guards.other_arm(branch).reaching(else_flow);
                self.guards.join(then_arm.into_iter().chain(else_arm));
                return Ok(then_flow | else_flow);
            }
            Stmt::While { condition, body } => {
                self.invalidate_writes(s.inst, stmt);
                self.eval_expr(s, condition)?;
                let mark = self.guards.branch();
                self.guards.condition(condition, true);
                let flow = self.eval_stmts(s, body)?;
                self.guards.truncate(mark);
                return Ok(loop_exits(flow, matches!(condition, Expr::Bool(true))));
            }
            Stmt::DoWhile { condition, body } => {
                self.invalidate_writes(s.inst, stmt);
                let mark = self.guards.branch();
                let flow = self.eval_stmts(s, body)?;
                self.guards.truncate(mark);
                self.eval_expr(s, condition)?;
                self.guards.truncate(mark);
                return Ok(loop_exits(flow, matches!(condition, Expr::Bool(true))));
            }
            Stmt::For {
                init,
                condition,
                update,
                body,
            } => {
                if let Some(init) = init {
                    self.eval_stmt(s, init)?;
                }
                self.invalidate_writes(s.inst, stmt);
                let mark = self.guards.branch();
                if let Some(cond) = condition {
                    self.eval_expr(s, cond)?;
                    self.guards.condition(cond, true);
                }
                let flow = self.eval_stmts(s, body)?;
                self.guards.truncate(mark);
                if let Some(upd) = update {
                    self.eval_expr(s, upd)?;
                    self.guards.truncate(mark);
                }
                let infinite = self.index.locals.for_of(init.as_deref()).is_none()
                    && condition
                        .as_ref()
                        .is_none_or(|c| matches!(c, Expr::Bool(true)));
                return Ok(loop_exits(flow, infinite));
            }
            Stmt::Try {
                body,
                catch,
                finally,
                byte_offset,
                ..
            } => {
                let branch = self.guards.branch();
                let before = std::mem::replace(&mut self.raised, Ty::BOTTOM);
                let mut exits = self.eval_stmts(s, body)?;
                let waits_first = self.waits_first(body);
                if let Some(catch) = catch {
                    let normal = self.guards.other_arm(branch).reaching(exits);
                    if waits_first {
                        self.guards.suspend();
                    }
                    self.invalidate_writes(s.inst, stmt);
                    let thrown = std::mem::replace(&mut self.raised, Ty::BOTTOM);
                    // Native operations can throw without an explicit HIR call.
                    let native = self.types.native(Home::ErrorPrototype);
                    let reason = self.types.join_reasons(thrown, native);
                    if let Some((id, _)) = &catch.param {
                        self.guards.invalidate_binding(*id);
                        if let Some(lidx) = self.index.local_idx(*id) {
                            if self.index.local(lidx).observes_exception() {
                                self.observe_exception(reason);
                            }
                            let value = self.types.caught_value(reason);
                            self.write_local_value(s, lidx, value)?;
                        }
                    }
                    let caught = self.eval_stmts(s, &catch.body)?;
                    let handled = self.guards.other_arm(branch).reaching(caught);
                    self.guards.join(normal.into_iter().chain(handled));
                    // Perry's using finalizer rethrows the completion saved by this catch.
                    if finally.is_none() || !self.hir.declarations.using_sites.contains(byte_offset)
                    {
                        exits |= caught;
                    }
                }
                let protected = std::mem::replace(&mut self.raised, Ty::BOTTOM);
                let cleanup = match finally {
                    Some(finally) => {
                        self.guards.truncate(branch);
                        if waits_first {
                            self.guards.suspend();
                        }
                        self.invalidate_writes(s.inst, stmt);
                        self.eval_stmts(s, finally)?
                    }
                    None => FALLTHROUGH,
                };
                self.raise_type(before);
                if cleanup & FALLTHROUGH != 0 {
                    self.raise_type(protected);
                }
                return Ok(sequence(cleanup, exits));
            }
            Stmt::Switch {
                discriminant,
                cases,
                ..
            } => {
                let value = self.eval_expr(s, discriminant)?;
                let mut searching = true;
                let mut entries = Vec::with_capacity(cases.len());
                for case in cases {
                    let matched = if let Some(test) = &case.test {
                        let matched = if searching {
                            if let Some(literal) = self.literal_type(test) {
                                self.types.compare_literals(
                                    perry_hir::ir::CompareOp::Eq,
                                    value,
                                    literal,
                                )
                            } else {
                                self.eval_expr(s, test)?;
                                None
                            }
                        } else {
                            Some(false)
                        };
                        self.select(s.inst, test, matched.map(usize::from));
                        searching &= matched != Some(true);
                        matched
                    } else {
                        None
                    };
                    entries.push(matched != Some(false));
                }
                let mut exits = 0;
                let mut default = false;
                let mark = self.guards.branch();
                for (index, (case, entry)) in cases.iter().zip(entries).enumerate() {
                    let reachable = if case.test.is_none() {
                        default = true;
                        searching
                    } else {
                        entry
                    };
                    if reachable || exits & FALLTHROUGH != 0 {
                        self.guards.truncate(mark);
                        if exits & FALLTHROUGH == 0 {
                            self.guards.switch_case(discriminant, cases, index);
                        }
                        exits = sequence(exits | FALLTHROUGH, self.eval_stmts(s, &case.body)?);
                    }
                }
                self.guards.truncate(mark);
                if searching && !default || exits & BREAK != 0 {
                    exits |= FALLTHROUGH;
                }
                return Ok(exits & !BREAK);
            }
            Stmt::Labeled { body, .. } => {
                // A `break` reaches the end of the label before the guards that follow it.
                let mark = self.guards.branch();
                self.eval_stmt(s, body)?;
                self.guards.truncate(mark);
            }
            _ => {}
        }
        Ok(FALLTHROUGH)
    }

    pub(super) fn finish<'r>(
        mut self,
        init_inst: InstanceId,
        exports: hir_compat::Witnesses<'r, ExportRoot>,
    ) -> Inference<'r> {
        let mut live_helpers = std::collections::BTreeSet::new();
        let live_instances = self.live_instances(|id| {
            live_helpers.insert(id);
        });
        let builtins = self.installed_builtins(&live_instances);
        let declared = self.unreached_slots(&live_instances);
        let facts = self.facts.finish(self.types);
        Inference {
            exports,
            function_ids: self.function_ids,
            solved: Solved {
                exception_displays: self.exception_displays,
                resources: self.resources,
                init_inst,
                instances: self.instances,
                class_insts: self.class_insts,
                locations: facts.locations,
                boxed: self.boxed,
                template_uses: self.template_uses,
                dispatch_arms: self.dispatch_arms,
                helpers: self.helpers,
                collapsed_locals: self.collapsed_locals,
                inst_sites: self.inst_sites,
                live_instances,
                live_helpers,
                escaping_env_templates: facts.escaping_env_templates,
                flags: facts.flags,
                declared,
                present_receivers: self.present_receivers,
                builtins,
                generated_calls: self.generated_calls,
            },
        }
    }

    /// Iteration reads a hole as `undefined` only on arrays that can have holes.
    pub(super) fn element_read(&mut self, inst: InstanceId, ty: Ty, elem: Ty) -> Ty {
        if !matches!(elem, Ty::DYNAMIC | Ty::OPEN)
            && self.type_may_be_array(ty)
            && self.facts.observed(inst, Observation::SparseArrays)
            && self.changed(inst, ty, Probe::Holes)
        {
            self.types.with_absences(elem, Absence::Undefined)
        } else {
            elem
        }
    }

    fn waits_first(&mut self, body: &[Stmt]) -> bool {
        let value = match body.first() {
            Some(Stmt::Expr(Expr::LocalSet(_, value))) => value.as_ref(),
            Some(
                Stmt::Expr(value)
                | Stmt::Let {
                    init: Some(value), ..
                },
            ) => value,
            _ => return false,
        };
        let Expr::Await(operand, _) = value else {
            return false;
        };
        match operand.as_ref() {
            Expr::LocalGet(id) => {
                (self.index.locals.row(*id)).is_some_and(|local| local.sharing.guard().is_none())
            }
            operand => {
                self.literal_type(operand).is_some()
                    || matches!(operand, Expr::Null | Expr::Undefined)
            }
        }
    }

    pub(super) fn type_may_be_array(&self, ty: Ty) -> bool {
        self.types
            .alternatives(ty)
            .iter()
            .any(|&member| self.types.instance_test(member, "Array") == Some(true))
    }
}
