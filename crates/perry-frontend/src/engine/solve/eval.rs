//! Statement, instance, local-slot, cell, and finalization logic for solver instances.
use super::*;
use crate::completion::FALLTHROUGH;

impl<'h, 'a> Solver<'h, 'a> {
    /// A fresh literal can retain a member of its contextual union instead of widening its tag.
    fn contextual_record(
        &mut self,
        inst: InstanceId,
        expr: &'h Expr,
        stored: Ty,
        declared: Option<Ty>,
    ) -> Option<Ty> {
        let props = self.types.closed_record(stored)?;
        let fresh = self.fresh_result_type(expr, stored);
        if fresh == stored {
            return None;
        }
        let inputs = self.types.tuple_slice(self.instances[inst].args).to_vec();
        for context in declared.into_iter().chain(inputs) {
            let mut resolver = shapes::generics::Resolver::new(self.ctx, self.decls, self.types);
            let Some(shape) = resolver.structure(context) else {
                continue;
            };
            let TyKind::Union(arms) = resolver.types.kind(shape) else {
                continue;
            };
            for id in resolver.types.items(arms) {
                let arm = resolver.types[id];
                let Some(fields) = resolver.record(arm, 0) else {
                    continue;
                };
                let expected = resolver.types.object_slice(fields);
                let actual = resolver.types.object_slice(props);
                if actual.len() == expected.len()
                    && actual
                        .iter()
                        .all(|field| expected.iter().any(|decl| field.name == decl.name))
                    && resolver
                        .types
                        .accepts_result(self.ctx, self.decls, arm, fresh, |_| None)
                {
                    return Some(arm);
                }
            }
        }
        None
    }

    pub(super) fn callee_throws(&mut self, reader: InstanceId, target: InstanceId) -> Ty {
        self.facts
            .read_storage(reader, self.instances[target].throw_loc)
            .1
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
        .unwrap_or_else(|| self.types.named(self.ctx, "Error"))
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
        let (root, old) = self.facts.resolve(loc);
        let reason = self.types.join_reasons(old, reason);
        if reason == Ty::OPEN {
            self.observe_exception(reason);
        }
        self.facts.set(root, reason);
    }

    pub(super) fn raise_type(&mut self, reason: Ty) {
        self.raised.ty = self.types.join_reasons(self.raised.ty, reason);
        if self.raised.ty == Ty::OPEN {
            self.observe_exception(self.raised.ty);
        }
    }

    fn raise_value(&mut self, value: Value) {
        self.raise_type(value.ty);
        self.raised.origin = self.facts.origins.join(self.raised.origin, value.origin);
    }

    pub(super) fn evaluate_instance(&mut self, inst_id: InstanceId) -> Result<()> {
        debug_assert_eq!(self.raised, Value::pending(Ty::BOTTOM));
        self.evaluate_body(inst_id)?;
        let reason = std::mem::replace(&mut self.raised, Value::pending(Ty::BOTTOM));
        let throw = self.instances[inst_id].throw_loc;
        self.write_reason(throw, reason.ty);
        self.facts.write_origin(throw, reason.origin);
        if self.instances[inst_id].invocation.boxed() {
            self.make_dynamic(self.facts[self.instances[inst_id].return_loc]);
        }
        if self.instances[inst_id].is_witness
            || self.instances[inst_id].invocation.boxed()
            || self.instances[inst_id].template == TemplateId::INIT
        {
            let escaping = self.facts[self.instances[inst_id].throw_loc];
            self.observe_exception(escaping);
        }
        Ok(())
    }

    fn evaluate_body(&mut self, inst_id: InstanceId) -> Result<()> {
        let inst = &self.instances[inst_id];
        let is_witness = inst.is_witness;
        let (template, receiver, return_loc, declared_result, args_ty) = (
            inst.template,
            inst.receiver,
            inst.return_loc,
            inst.declared_result,
            inst.args,
        );
        let view = self.index.view(template);
        if let TemplateKind::Settler { kind, site, offset } = view.kind {
            let arg = self
                .types
                .tuple_slice(args_ty)
                .first()
                .copied()
                .unwrap_or(Ty::VOID);
            let loc = SiteEntry::promise(&self.inst_sites, inst.capture_owner, site)?;
            let body = match kind {
                perry_mir::SettleKind::Reject => {
                    let payload = self.exception_payload(inst_id, arg);
                    let reason = self.caught_reason(arg).unwrap_or(arg);
                    self.reject_cell(loc, reason);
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
                        (crate::source::Settlement::Direct(arg), Ty::BOTTOM)
                    } else {
                        self.adoption(inst_id, arg, offset, crate::source::Adoption::Resolve)?
                    };
                    self.reject_cell(loc, reason);
                    let payload = plan.value();
                    let value = self.escaping_type(inst_id, payload);
                    let value = self
                        .types
                        .normalize_for_storage(self.ctx, self.decls, value);
                    self.write_loc(loc, value);
                    Settler::Resolve(plan)
                }
            };
            let entry = self.inst_sites[inst_id].entry(site, SiteEntry::default);
            if entry.settler() != Some(body) {
                entry.resolution = Some(SiteResolution::Settle(body));
                self.facts.mark(Fact::Effects(inst_id));
            }
            return Ok(());
        }
        // A generator resumes at its yield with the argument to Generator.throw.
        self.facts.flags.throws_symbol |= view.generator_controls.is_some();
        if let TemplateKind::Builtin(builtin) = view.kind {
            if !self.facts.has_source(inst_id, DynamicSource::BoxedCall) {
                return Ok(());
            }
            if matches!(
                builtin.action,
                crate::engine::boundary::BoxedBuiltin::StringIterator
                    | crate::engine::boundary::BoxedBuiltin::Numeric(_)
            ) {
                self.reflective_call(inst_id, Runtime::ToPrimitive, None)?;
            }
            return Ok(());
        }
        self.seed_inputs(inst_id);
        let mut s = EvalState::new(inst_id, receiver);
        s.contract_result = self.callback_results.get(&inst_id).map(|_| Ty::NEVER);

        for (p_idx, param) in view.params.iter().enumerate() {
            if let Some(local) = self.index.local_idx(param.id)
                && self.index.locals.rows[local].observes_exception()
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
                let loc = self.class_field_loc(id, &field.name).ok_or_else(|| {
                    Diagnostic::internal("declared field missing from instance layout")
                })?;
                let ty = self.eval_expr(&mut s, init)?;
                let ty = self.escaping_type(inst_id, ty);
                self.place(ty)?;
                self.store_initial_field(inst_id, &field.name, self.operand(init));
                let dest = self.write_class_field(inst_id, id, loc, init, ty);
                self.record_coercion(inst_id, init, ty, dest);
            }
            return Ok(());
        }

        let falls_through = self.eval_stmts(&mut s, view.body)? & FALLTHROUGH != 0;
        if let Some(mut result) = s.contract_result {
            if falls_through {
                result = self.types.union(&[result, Ty::VOID]);
            }
            if view.is_async {
                result = self.types.promise(result);
            }
            self.callback_results.insert(inst_id, result);
        }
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
            return Ok(());
        }
        let returned = match (s.has_return_value, falls_through) {
            (true, true) => {
                self.facts.flow(return_loc, Value::scalar(Ty::VOID));
                self.types.join(s.returned, Ty::VOID)
            }
            (true, false) => s.returned,
            (false, true) => Ty::VOID,
            (false, false) => Ty::NEVER,
        };
        if let Some(declared) = declared_result.filter(|&ty| !self.types.annotates_function(ty)) {
            let preserve = !is_witness && !self.instances[inst_id].invocation.boxed();
            let result = if view.is_async
                && let TyKind::Promise(value, _) = self.types.kind(declared)
            {
                let reason = self.callee_throws(inst_id, inst_id);
                let payload = if preserve {
                    self.result_layout(inst_id, value, returned)
                } else {
                    value
                };
                self.types.promise_rejecting(payload, reason)
            } else if !s.has_return_value && !falls_through {
                Ty::NEVER
            } else if preserve
                && !self.index.in_runtime(template)
                && self.array_annotation(declared)
                && self
                    .facts
                    .array_boundary(inst_id, self.facts.values[return_loc].origin)
            {
                Ty::DYNAMIC
            } else if preserve {
                self.contextual_promise(inst_id, declared, returned)
                    .unwrap_or_else(|| self.result_layout(inst_id, declared, returned))
            } else if let TyKind::Promise(value, _) = self.types.kind(declared) {
                let reason = self.promise_reason(inst_id, returned);
                self.types.promise_rejecting(value, reason)
            } else {
                declared
            };
            self.write_loc(return_loc, result);
        } else {
            let mut result_ty = returned;
            self.instances[inst_id].partial_record_result = (self.types.is_open(result_ty)
                && matches!(self.types.kind(result_ty), TyKind::Object { .. }))
            .then_some(result_ty);
            if view.is_async {
                if let TyKind::Cell {
                    loc: inner_loc,
                    kind: CellKind::Promise,
                } = self.types.kind(self.facts[return_loc])
                {
                    if result_ty != Ty::BOTTOM {
                        self.write_loc(inner_loc, result_ty);
                    }
                    let reason = self.callee_throws(inst_id, inst_id);
                    self.reject_cell(inner_loc, reason);
                    return Ok(());
                }
                let reason = self.callee_throws(inst_id, inst_id);
                result_ty = self.types.promise_rejecting(result_ty, reason);
            }
            if !self.types.is_open(result_ty) {
                self.write_loc(return_loc, result_ty);
            }
        }
        Ok(())
    }

    pub(super) fn local_location(&self, inst: InstanceId, local: LocalIdx) -> Option<LocId> {
        CaptureOwner::Instance(inst).location(
            &self.instances,
            self.index.locals.rows[local],
            self.collapsed_locals[local],
        )
    }

    pub(super) fn read_local_value(&mut self, inst: InstanceId, local: LocalIdx) -> Option<Ty> {
        let loc = self.local_location(inst, local)?;
        Some(if self.index.locals.rows[local].shared() {
            self.facts.read_storage(inst, loc).1
        } else {
            self.facts[loc]
        })
    }

    pub(super) fn write_local_value(
        &mut self,
        s: &mut EvalState,
        local: LocalIdx,
        value: Ty,
    ) -> Result<()> {
        let info = self.index.locals.rows[local];
        if let Some(loc) = self.collapsed_locals[local] {
            self.write_loc(loc, value);
        }
        let loc = self.local_location(s.inst, local).ok_or_else(|| {
            perry_wit_diagnostics::internal!("missing storage for local {}", info.id)
        })?;
        if info.shared() {
            self.write_loc(loc, value);
        } else {
            s.local_changed |= self.facts.join(self.types, loc, value);
            if self.facts[loc] == Ty::DYNAMIC {
                self.make_dynamic(value);
            }
        }
        Ok(())
    }

    pub(super) fn invalidate_local_array(&mut self, ty: Ty) {
        let (stripped, _) = self.types.strip_nullish(ty);
        if let TyKind::Cell {
            loc,
            kind: CellKind::LocalArray,
        } = self.types.kind(stripped)
        {
            self.write_loc(loc, Ty::OPEN);
        }
    }

    pub(super) fn write_cell(&mut self, elem_loc: LocId, val_ty: Ty) {
        if val_ty == Ty::BOTTOM {
            return;
        }
        let (root, stored) = self.facts.read_layout(elem_loc);
        if self.facts.declared_arrays.contains(root.index()) {
            self.require_layout(self.facts[root], val_ty);
            return;
        }
        // A boxed element holds a reference without embedding its layout.
        if stored == Ty::DYNAMIC {
            return;
        }
        let self_nested = self
            .types
            .contains_cell(val_ty, root, |loc| self.facts.read_layout(loc));
        if self_nested {
            self.facts.self_nested.insert(root.index());
        }
        let next = if self_nested || self.types.is_open(val_ty) {
            Ty::OPEN
        } else {
            self.types
                .normalize_for_storage(self.ctx, self.decls, val_ty)
        };
        if self.is_shaped_as(next, stored) || self.is_shaped_as(stored, next) {
            return;
        }
        if let Some(element) = self.types.shared_record(self.ctx, self.decls, stored, next) {
            self.facts.set(root, element);
            return;
        }
        self.write_loc(elem_loc, next);
    }

    pub(super) fn push_values(
        &mut self,
        inst: InstanceId,
        target: Ty,
        values: &[Expr],
        types: &[Ty],
    ) -> bool {
        let pushed = self.infer_element_write(target, types);
        self.coerce_array_write(inst, target, values, types);
        pushed
    }

    /// Infer the element constraint of an indexed write or of appending values.
    /// The evaluated operation publishes its reference payload separately.
    pub(super) fn infer_element_write(&mut self, receiver: Ty, values: &[Ty]) -> bool {
        let mut constrained = false;
        for i in 0..self.types.alternatives(&receiver).len() {
            let alternative = self.types.alternatives(&receiver)[i];
            if let Some(loc) = self.types.array_storage_loc(alternative) {
                constrained = true;
                for &value in values {
                    self.write_cell(loc, value);
                }
            }
        }
        constrained
    }

    pub(super) fn append_slot(&mut self, inst: InstanceId, array: &Expr, item: &Expr) {
        let base = self.operand(array);
        let value = self.operand(item);
        self.push_values(inst, base.ty, std::slice::from_ref(item), &[value.ty]);
        self.mutate(
            inst,
            base,
            Selector::Member(origins::Part::Data, origins::Property::Element),
            value,
        );
    }

    pub(super) fn push_argument(
        &mut self,
        inst: InstanceId,
        target: Ty,
        value: &Expr,
        ty: Ty,
        spread: bool,
    ) -> Result<()> {
        if spread {
            self.require_layout(target, ty);
            let source = self.resolve_cell_read(inst, ty);
            if let Some(element) = self.iteration_of(inst, source, value)?.element() {
                self.infer_element_write(target, &[element]);
            }
        } else {
            self.push_values(inst, target, std::slice::from_ref(value), &[ty]);
        }
        Ok(())
    }

    pub(super) fn resolve_cell_read(&mut self, inst_id: InstanceId, ty: Ty) -> Ty {
        let (stripped, abs) = self.types.strip_nullish(ty);
        if let Some(loc) = self.types.array_storage_loc(stripped) {
            let elem = self.facts.read_storage(inst_id, loc).1;
            if elem == Ty::BOTTOM {
                return Ty::BOTTOM;
            }
            let arr = self.types.array(elem);
            return self.types.with_absences(arr, abs);
        }
        match self.types.kind(stripped) {
            TyKind::Cell {
                loc,
                kind: CellKind::Promise,
            } => {
                let elem = self.facts.read_storage(inst_id, loc).1;
                let reason = self.promise_reason(inst_id, stripped);
                let promise = self.types.promise_rejecting(elem, reason);
                self.types.with_absences(promise, abs)
            }
            TyKind::Union(span) => {
                let members = self.types.ty_slice(span);
                if !members.iter().any(|&m| {
                    matches!(self.types.kind(m), TyKind::Cell { .. })
                        || self.types.tracked_array(m).is_some()
                }) {
                    return ty;
                }
                let members = members.to_vec();
                let mut joined = Ty::BOTTOM;
                for m in members {
                    let r = self.resolve_cell_read(inst_id, m);
                    if r == Ty::BOTTOM {
                        return Ty::BOTTOM;
                    }
                    joined = self.types.join(joined, r);
                }
                self.types.with_absences(joined, abs)
            }
            _ => ty,
        }
    }

    pub(super) fn site_mut(&mut self, inst: InstanceId, expr: &Expr) -> Result<&mut SiteEntry> {
        let site = self
            .index
            .expressions
            .index(expr)
            .ok_or_else(|| Diagnostic::internal("operand missing from lexical site index"))?;
        Ok(self.inst_sites[inst].entry(site, SiteEntry::default))
    }

    fn select(&mut self, inst: InstanceId, expr: &Expr, selected: Option<usize>) {
        let index = self
            .index
            .expressions
            .index(expr)
            .and_then(|i| self.index.expressions.controls.get(i));
        if let Some(&index) = index {
            self.inst_sites[inst]
                .entry(index, SiteEntry::default)
                .resolution = selected.map(SiteResolution::Selected);
        }
    }

    pub(super) fn record_site(&mut self, inst: InstanceId, expr: &Expr, res: SiteResolution) {
        for call in res.immediate_calls() {
            let reason = self.call_throws(inst, call);
            self.raise_type(reason);
        }
        if let SiteResolution::ClassNew(mut id) = res {
            loop {
                for target in self.class_insts[id].constructor_calls() {
                    let reason = self.call_throws(inst, target.call(true));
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
            SiteResolution::DynamicMember(_) | SiteResolution::NullishReceiver
        ) {
            self.raise_type(Ty::BOXED_REASON);
        }
        let Some(site) = self.index.expressions.index(expr) else {
            panic!("a resolved expression outside the lexical site index");
        };
        self.inst_sites[inst]
            .entry(site, SiteEntry::default)
            .resolution = Some(res);
    }

    pub(super) fn initialize_binding(
        &mut self,
        s: &mut EvalState,
        lidx: LocalIdx,
        init: Option<&'h Expr>,
        feedback: Feedback,
    ) -> Result<()> {
        let local = self.index.locals.rows[lidx];
        let is_inferred = !local.flags.is_explicit();
        let declared = local.declared;
        let declared = if !is_inferred {
            let declared = self
                .index
                .substitute(self.types, declared, &self.type_bindings[s.inst]);
            self.instantiate_annotated_class(declared, 0, Some(s.inst))?
        } else {
            declared
        };
        let regex = !is_inferred && self.regex_annotation(declared);
        // A definition in a block or function makes a class each time it runs, which an
        // annotation does not tell apart: the binding holds what it stores.
        let evaluated_class = matches!(self.types.kind(declared), TyKind::ClassInst(id)
                    if self.index.class(self.class_insts[id].class).declaration.is_nested);
        let infer_functions = match self.types.kind(declared) {
            TyKind::Array(item) => self.infers_callable_items(item),
            _ => self.types.annotates_function(declared),
        };
        let needs_context = is_inferred
            || self.types.is_open(declared)
            || infer_functions
            || evaluated_class
            || regex && init.is_some();
        let defer_storage = !needs_context
            && init.is_some()
            && (matches!(self.types.kind(declared), TyKind::Object { .. })
                || self.array_annotation(declared)
                || self.structural_annotation(declared)
                || self.collection_kind(declared).is_some());
        if !needs_context && !defer_storage {
            self.write_local_value(s, lidx, declared)?;
        }
        let is_i64_cast = is_inferred
            && self
                .types
                .integer_domain(self.ctx, self.decls, declared)
                .is_some_and(|domain| domain.bits() == 64);
        if is_i64_cast {
            self.write_local_value(s, lidx, declared)?;
        }

        if let Some(init_expr) = init {
            // A bare `any[]`, written or such as HIR declares for the cell through which
            // a class's own code reads the class, holds what code writes into it later.
            let bare_array = matches!(self.types.kind(declared), TyKind::Array(e) if e == Ty::OPEN);
            let open_array = bare_array
                && (!is_inferred
                    || local.flags.contains(LocalFlags::GENERATED)
                    || local.flags.contains(LocalFlags::ELEMENT_WRITTEN));
            let callable_array = !is_inferred
                && infer_functions
                && matches!(self.types.kind(declared), TyKind::Array(_));
            if let Expr::Array(items, _) = init_expr
                && (callable_array || open_array && !items.is_empty())
            {
                let array = self.array_literal(s, init_expr, items, Some(declared))?;
                let value = self.complete_value(s.inst, init_expr, array);
                self.bind_value(s.inst, lidx, value, feedback);
                self.write_local_value(s, lidx, array)?;
                return Ok(());
            }
            let cell_kind = if matches!(init_expr, Expr::Array(items, _) if items.is_empty()) {
                if is_inferred || infer_functions {
                    Some(CellKind::Array)
                } else if bare_array {
                    Some(CellKind::LocalArray)
                } else {
                    None
                }
            } else if needs_context
                && self
                    .index
                    .expressions
                    .object_fields(init_expr)
                    .is_some_and(|mut fields| fields.next().is_none())
            {
                let value = self.complete_value(s.inst, init_expr, Ty::DYNAMIC);
                self.bind_value(s.inst, lidx, value, feedback);
                self.write_local_value(s, lidx, Ty::DYNAMIC)?;
                return Ok(());
            } else {
                None
            };
            if let Some(kind) = cell_kind {
                let cell = self.alloc_expr_cell(s.inst, init_expr, kind)?;
                let value = self.complete_value(s.inst, init_expr, cell);
                self.bind_value(s.inst, lidx, value, feedback);
                self.write_local_value(s, lidx, cell)?;
                return Ok(());
            }
            let initial = self.eval_operand(s, init_expr, (!is_inferred).then_some(declared))?;
            self.bind_value(s.inst, lidx, initial, feedback);
            if !local.reassigned() || matches!(local.role, Some(hir_compat::Binding::Temporary)) {
                self.bind_keys(lidx, init_expr, origins::KeySource::Initializer);
            }
            if !local.reassigned()
                && local.owner == self.instances[s.inst].template
                && let Some(fields) = self.index.expressions.object_fields(init_expr)
            {
                for (name, value) in fields {
                    if self.operand(value).origin != Provenance::EMPTY
                        && let Some(index) = self.index.expressions.index(value)
                    {
                        self.guards.store(local.id, name, index);
                    }
                }
            }
            let init_ty = initial.ty;
            let init_ty = if is_inferred && !local.reassigned() {
                self.literal_type(init_expr).unwrap_or(init_ty)
            } else {
                init_ty
            };
            let is_kind = |t, k| matches!(self.types.kind(t), TyKind::Named(id) if perry_mir::ValueKind::builtin(id.get(self.ctx)) == Some(k));
            let keep_declared = !is_i64_cast
                && needs_context
                && (init_ty == Ty::DYNAMIC
                    && (!is_inferred || local.flags.contains(LocalFlags::ASSERTED))
                    && !self.types.annotates_function(declared)
                    || regex && !matches!(self.types.kind(init_ty), TyKind::Regex(_))
                    || (is_kind(declared, perry_mir::ValueKind::Reader)
                        && !is_kind(init_ty, perry_mir::ValueKind::ByobReader)))
                && !self.types.is_open(declared)
                && !evaluated_class;
            if matches!(self.types.kind(init_ty), TyKind::Func(_))
                || self.is_tagged_func_union_in(init_ty, s.inst)
            {
                self.write_local_value(s, lidx, init_ty)?;
            } else if !is_inferred
                && let Some(promise) = self.contextual_promise(s.inst, declared, init_ty)
            {
                self.write_local_value(s, lidx, promise)?;
            } else if (defer_storage || local.flags.contains(LocalFlags::ASSERTED))
                && !local.reassigned()
                && !matches!(init_expr, Expr::JsonParse(_))
                && self.index.expressions.object_fields(init_expr).is_none()
                && self.identity_view(declared, init_ty)
            {
                self.write_local_value(s, lidx, init_ty)?;
            } else if defer_storage || keep_declared {
                let current = self.read_local_value(s.inst, lidx);
                let stored =
                    self.placed_storage(Placement::Variable, s.inst, declared, init_ty, current);
                // An annotated tuple needs a common array layout only if it meets
                // another list. Keep the allocation separate from its slot types.
                let stored = if matches!(init_expr, Expr::Array(..))
                    && current != Some(Ty::DYNAMIC)
                    && matches!(self.types.kind(stored), TyKind::Tuple(_))
                {
                    let loc = current
                        .and_then(|ty| self.types.tuple_layout(ty))
                        .unwrap_or_else(|| self.facts.alloc(Ty::BOTTOM));
                    self.types.array_at(stored, loc)
                } else {
                    stored
                };
                self.write_local_value(s, lidx, stored)?;
            } else if !is_i64_cast && needs_context {
                let stored = if !local.reassigned()
                    && (self.types.widened(init_ty) != init_ty
                        || self.types.alternatives(&init_ty).contains(&Ty::SYMBOL))
                {
                    init_ty
                } else if matches!(init_expr, Expr::Undefined) && local.starts_undefined() {
                    Ty::BOTTOM
                } else {
                    self.types
                        .normalize_for_storage(self.ctx, self.decls, init_ty)
                };
                self.write_local_value(s, lidx, stored)?;
            }
            if let Some(cur) = self.read_local_value(s.inst, lidx) {
                self.record_coercion(s.inst, init_expr, init_ty, cur);
            }
        }
        Ok(())
    }

    fn eval_stmts(&mut self, s: &mut EvalState, stmts: &'h [Stmt]) -> Result<u8> {
        use crate::completion::*;
        let mut exits = FALLTHROUGH;
        let mut previous = None;
        let mut remaining = stmts;
        while exits & FALLTHROUGH != 0
            && let Some((stmt, rest)) = remaining.split_first()
        {
            if let Some((value, _)) = self.index.locals.iterator_result(remaining) {
                self.eval_coerced(s, value, Ty::DYNAMIC)?;
                let origin = self.step_result(s.inst, value);
                self.facts
                    .flow(self.instances[s.inst].return_loc, Value::dynamic(origin));
                s.has_return_value = true;
                s.returned = Ty::DYNAMIC;
                exits = sequence(exits, RETURN);
                break;
            }
            if let Some((element, tail)) = self.index.locals.element(remaining) {
                let value = self.eval_expr(s, element.value)?;
                let ty = match element.available {
                    hir_compat::Availability::Known(true) => value,
                    hir_compat::Availability::Known(false) => Ty::VOID,
                    hir_compat::Availability::Test(_) => {
                        self.types.with_absences(value, Absence::Undefined)
                    }
                };
                if let Some(local) = self.index.local_idx(element.id) {
                    self.bind_value(
                        s.inst,
                        local,
                        self.operand(element.value),
                        Feedback::Possible,
                    );
                    self.bind_keys(local, element.value, origins::KeySource::Initializer);
                    self.write_local_value(s, local, ty)?;
                }
                previous = None;
                remaining = tail;
            } else {
                exits = sequence(exits, self.eval_stmt(s, stmt, previous)?);
                previous = Some(stmt);
                remaining = rest;
            }
        }
        Ok(exits)
    }

    /// Publishing only the empty branch of a built-in such as pop() can
    /// permanently widen its callers before the element type arrives.
    fn pending_runtime_value(&self, inst: InstanceId, ty: Ty) -> bool {
        ty == Ty::BOTTOM && self.index.in_runtime(self.instances[inst].template)
    }

    fn eval_stmt(
        &mut self,
        s: &mut EvalState,
        stmt: &'h Stmt,
        previous: Option<&'h Stmt>,
    ) -> Result<u8> {
        use crate::completion::*;
        if let Some(body) = self.index.locals.normalized_statements(stmt) {
            return self.eval_stmts(s, body);
        }
        match stmt {
            Stmt::Let {
                id,
                init,
                lexical,
                mutable,
                ..
            } => {
                let Some(lidx) = self.index.local_idx(*id) else {
                    if let Some(init) = init {
                        self.eval_expr(s, init)?;
                    }
                    return Ok(FALLTHROUGH);
                };
                let init = self.index.locals.initializer(*id, init.as_ref());
                let feedback = if *lexical || !*mutable {
                    Feedback::Impossible
                } else {
                    Feedback::Possible
                };
                if let Some(iteration) = self.index.locals.for_of(Some(stmt)) {
                    let source = iteration.source;
                    let inst = s.inst;
                    let item = self.eval_with(s, source, None, |solver, value| {
                        let value = solver.tuple_elements(inst, source, value.ty);
                        let ty = solver.resolve_cell_read(inst, value);
                        let elem = solver
                            .iteration_of(inst, ty, source)?
                            .element()
                            .unwrap_or(Ty::OPEN);
                        let ty = solver.element_read(inst, source, ty, elem);
                        let origin =
                            solver.bind_keys(lidx, source, origins::KeySource::Element(inst));
                        let range = solver.iterated_range(inst, source, ty);
                        Ok(Value {
                            range,
                            ..Value::new(ty, origin)
                        })
                    })?;
                    self.bind_value(inst, lidx, item, feedback);
                    self.write_local_value(s, lidx, item.ty)?;
                    return Ok(FALLTHROUGH);
                }
                self.initialize_binding(s, lidx, init, feedback)?;
                if init.is_some_and(|expr| self.guards.is_dense_index(expr)) {
                    self.guards.mark_dense_index(*id);
                }
                // Repeated var declarations write the existing binding, including across a loop or catch.
                if !lexical
                    && self.index.locals.rows[lidx].reassigned()
                    && let Some(site) = init.and_then(|e| self.index.expressions.index(e))
                {
                    self.record_write(s.inst, Point::Expression(site), Write::Local(*id));
                    self.guards.invalidate_binding(*id, false);
                }
            }
            Stmt::Throw(e) => {
                let value = self.eval_expr(s, e)?;
                let reason = self.caught_reason(value).unwrap_or(value);
                self.raise_value(Value::new(reason, self.operand(e).origin));
                self.record_throw(s, e, value)?;
                return Ok(0);
            }
            Stmt::Break => return Ok(BREAK),
            Stmt::Continue => return Ok(CONTINUE),
            Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => return Ok(LABELLED),
            Stmt::Expr(e) if crate::engine::boundary::inert(e) => {}
            Stmt::Expr(e) => {
                if self.eval_expr(s, e)? == Ty::NEVER {
                    return Ok(0);
                }
            }
            Stmt::Return(value, offset) => {
                s.has_return_value = true;
                let inst = &self.instances[s.inst];
                let annotation = inst.declared_result;
                let declared = match annotation.map(|ty| self.types.kind(ty)) {
                    Some(TyKind::Promise(result, _)) if self.index.view(inst.template).is_async => {
                        Some(result)
                    }
                    _ => annotation,
                };
                let returned = match value {
                    Some(e) => self.eval_operand(s, e, declared)?,
                    None => Value::scalar(Ty::VOID),
                };
                let returned = if self.index.view(self.instances[s.inst].template).is_async
                    && let Some(expr) = value
                {
                    let (ty, origin) = self.async_result(s.inst, expr, returned, *offset)?;
                    Value::new(ty, origin)
                } else {
                    returned
                };
                self.facts.flow(self.instances[s.inst].return_loc, returned);
                let mut ty = returned.ty;
                if let TemplateKind::ClassConstructor(class) =
                    self.index.view(self.instances[s.inst].template).kind
                {
                    if let Some(expr) = value
                        && !matches!(expr, Expr::This)
                        && self.may_be_object(returned.ty)
                    {
                        self.facts
                            .mark_dynamic(self.index.class(class).identity_template());
                        self.read_dynamic(s.inst, expr, returned.ty);
                    }
                    return Ok(RETURN);
                }
                if self.pending_runtime_value(s.inst, ty) {
                    s.deferred = true;
                    return Ok(RETURN);
                }
                if matches!(value, Some(Expr::Array(elements, _)) if elements.is_empty())
                    && let Some(list) = self.instances[s.inst].list_result
                {
                    ty = list;
                }
                if self.instances[s.inst].is_witness {
                    self.observe_promise_rejections(s.inst, std::slice::from_ref(&ty));
                }
                if let Some(inferred) = s.contract_result {
                    let returned = value.as_ref().map_or(ty, |e| self.fresh_result_type(e, ty));
                    let returned = if returned == Ty::BOTTOM {
                        Ty::OPEN
                    } else {
                        returned
                    };
                    s.contract_result = Some(self.types.union(&[inferred, returned]));
                }
                if let Some(expr) = value {
                    ty = self
                        .contextual_record(s.inst, expr, ty, declared)
                        .unwrap_or(ty);
                }
                let norm = if matches!(self.types.kind(ty), TyKind::BooleanLiteral(_)) {
                    ty
                } else {
                    self.types.normalize_for_storage(self.ctx, self.decls, ty)
                };
                let norm = self.escaping_type(s.inst, norm);
                let callable = declared.filter(|&ty| self.types.annotates_function(ty));
                let returned = match callable {
                    Some(expected) => self
                        .callable_layout(expected, norm)
                        .map_err(|err| self.annotate_expr_error(s, err, *offset))?,
                    None => norm,
                };
                s.returned = self.join_values(s.returned, returned);
                s.returned = self.escaping_type(s.inst, s.returned);
                if let Some(e) = value {
                    let inst = &self.instances[s.inst];
                    let dst = match declared {
                        _ if inst.invocation.boxed() => Ty::DYNAMIC,
                        Some(declared) if callable.is_none() => self
                            .contextual_promise(s.inst, declared, norm)
                            .unwrap_or(declared),
                        _ => {
                            let async_result = self.index.view(inst.template).is_async;
                            let previous = self.facts.read_storage(s.inst, inst.return_loc).1;
                            let previous = if async_result {
                                self.awaited_type(s.inst, previous)
                            } else {
                                previous
                            };
                            self.join_values(previous, s.returned)
                        }
                    };
                    self.record_coercion(s.inst, e, norm, dst);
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
                let known = self.types.truth(self.ctx, ty, false);
                self.select(s.inst, condition, known.map(usize::from));
                let otherwise = else_branch.as_deref().unwrap_or(&[]);
                if let Some(truth) = known {
                    return self.eval_stmts(s, if truth { then_branch } else { otherwise });
                }
                let branch = self.guards.branch();
                self.guards.condition(condition, true);
                let then_flow = self.eval_stmts(s, then_branch)?;
                let then_arm = self.guards.other_arm(branch);
                self.guards.condition(condition, false);
                let else_flow = self.eval_stmts(s, otherwise)?;
                let [then_reaches, else_reaches] =
                    [then_flow, else_flow].map(|flow| flow & FALLTHROUGH != 0);
                self.guards
                    .join(branch, then_arm, then_reaches, else_reaches);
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
                    self.eval_stmt(s, init, None)?;
                }
                self.invalidate_writes(s.inst, stmt);
                let mark = self.guards.branch();
                if let Some(cond) = condition {
                    self.eval_expr(s, cond)?;
                    self.guards.condition(cond, true);
                }
                self.bound_loop_index(
                    init.as_deref().or(previous),
                    condition.as_ref(),
                    update.as_ref(),
                    body,
                );
                let flow = self.eval_stmts(s, body)?;
                self.guards.truncate(mark);
                if let Some(upd) = update {
                    if let Some(condition) = condition {
                        self.limit_step(s.inst, stmt, condition, upd);
                    }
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
                let before = std::mem::replace(&mut self.raised, Value::pending(Ty::BOTTOM));
                let start = self.guards.execution;
                let mut exits = self.eval_stmts(s, body)?;
                // Reading an initialized binding or a literal cannot throw before
                // the await. Otherwise catch or finally may run in the entry job.
                let abrupt = match body.first().and_then(awaited_operand) {
                    Some(Expr::LocalGet(id))
                        if self
                            .index
                            .locals
                            .row(*id)
                            .is_some_and(|row| row.sharing.guard().is_none()) =>
                    {
                        Execution::Resumed
                    }
                    Some(
                        Expr::Null
                        | Expr::Undefined
                        | Expr::Bool(_)
                        | Expr::String(_)
                        | Expr::WtfString(_)
                        | Expr::Number(_)
                        | Expr::Integer(_)
                        | Expr::BigInt(_),
                    ) => Execution::Resumed,
                    _ => start,
                };
                if let Some(catch) = catch {
                    let normal = self.guards.other_arm(branch);
                    self.guards.execution = abrupt;
                    self.invalidate_writes(s.inst, stmt);
                    let thrown = std::mem::replace(&mut self.raised, Value::pending(Ty::BOTTOM));
                    // Native operations can throw without an explicit HIR call.
                    let native = self.types.named(self.ctx, "Error");
                    let reason = self.types.join_reasons(thrown.ty, native);
                    if let Some((id, _)) = &catch.param {
                        self.guards.invalidate_binding(*id, false);
                        if let Some(lidx) = self.index.local_idx(*id) {
                            if self.index.locals.rows[lidx].observes_exception() {
                                self.observe_exception(reason);
                            }
                            let value = self.types.caught_value(reason);
                            self.bind_value(
                                s.inst,
                                lidx,
                                Value::new(value, thrown.origin),
                                Feedback::Possible,
                            );
                            self.write_local_value(s, lidx, value)?;
                        }
                    }
                    let caught = self.eval_stmts(s, &catch.body)?;
                    self.guards.join(
                        branch,
                        normal,
                        exits & FALLTHROUGH != 0,
                        caught & FALLTHROUGH != 0,
                    );
                    // Perry's using finalizer rethrows the completion saved by this catch.
                    if finally.is_none() || !self.hir.declarations.using_sites.contains(byte_offset)
                    {
                        exits |= caught;
                    }
                }
                let protected = std::mem::replace(&mut self.raised, Value::pending(Ty::BOTTOM));
                let cleanup = match finally {
                    Some(finally) => {
                        self.guards.truncate(branch);
                        self.guards.execution = abrupt;
                        self.invalidate_writes(s.inst, stmt);
                        self.eval_stmts(s, finally)?
                    }
                    None => FALLTHROUGH,
                };
                self.raise_value(before);
                if cleanup & FALLTHROUGH != 0 {
                    self.raise_value(protected);
                }
                return Ok(sequence(cleanup, exits));
            }
            Stmt::Switch {
                discriminant,
                cases,
                ..
            } => {
                let value = self.eval_expr(s, discriminant)?;
                let start = self.guards.execution;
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
                    self.guards.execution = start;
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
                self.eval_stmt(s, body, None)?;
                self.guards.truncate(mark);
            }
            _ => {}
        }
        Ok(FALLTHROUGH)
    }

    pub(super) fn finish(self, init_inst: InstanceId) -> Solved {
        let mut live_helpers = std::collections::BTreeSet::new();
        // Builtins installed on shared prototypes can be observed through a computed key.
        let analyzed = if self.result_contracts.is_empty() {
            BitSet::default()
        } else {
            self.analysis_instances()
        };
        let installed = self
            .boxed_builtin_targets()
            .filter(|id| analyzed.contains(id.index()));
        let live_instances = self.live_instances(installed, |id| {
            live_helpers.insert(id);
        });
        let builtins = self.installed_builtins(&live_instances);
        let facts = self.facts.finish();
        Solved {
            last_func_id: self.last_func_id,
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
            self_nested_locs: facts.self_nested_locs,
            flags: facts.flags,
            builtins,
            generated_calls: self.generated_calls,
        }
    }

    /// Reserve presence bits if a write can leave a hole in a compiled array.
    pub(super) fn note_element_write(&mut self, receiver: Ty) {
        if self.type_may_be_array(receiver) {
            self.facts.add_source(DynamicSource::SparseArrays);
        } else if receiver == Ty::DYNAMIC {
            self.facts.add_source(DynamicSource::DynamicElementWrite);
        }
    }

    /// Iteration reads a hole as `undefined` only on arrays that can have holes.
    pub(super) fn element_read(&mut self, inst: InstanceId, source: &Expr, ty: Ty, elem: Ty) -> Ty {
        if !matches!(elem, Ty::DYNAMIC | Ty::OPEN)
            && self.type_may_be_array(ty)
            && self.facts.has_source(inst, DynamicSource::SparseArrays)
            && self.has_property(inst, self.operand(source).origin, origins::Probe::Holes)
        {
            self.types.with_absences(elem, Absence::Undefined)
        } else {
            elem
        }
    }

    pub(super) fn type_may_be_array(&self, ty: Ty) -> bool {
        self.types
            .alternatives(&ty)
            .iter()
            .any(|&member| self.types.instance_test(self.ctx, member, "Array") == Some(true))
    }
}

pub(super) fn first_type_var_name(ty: &HirType) -> Option<&str> {
    match ty {
        HirType::TypeVar(name) => Some(name.as_str()),
        HirType::Array(inner) | HirType::Promise(inner) => first_type_var_name(inner),
        HirType::Tuple(items) | HirType::Union(items) => items.iter().find_map(first_type_var_name),
        HirType::Generic { type_args, .. } => type_args.iter().find_map(first_type_var_name),
        _ => None,
    }
}

fn awaited_operand(stmt: &Stmt) -> Option<&Expr> {
    let value = match stmt {
        Stmt::Expr(Expr::LocalSet(_, value)) => value.as_ref(),
        Stmt::Expr(value)
        | Stmt::Let {
            init: Some(value), ..
        } => value,
        _ => return None,
    };
    match value {
        Expr::Await(operand, _) => Some(operand),
        _ => None,
    }
}
