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
            let arms = resolver.types.ty_slice(arms).to_vec();
            for arm in arms {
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
        self.read_loc(self.instances[target].throw_loc, reader)
    }

    fn sync_throws(&mut self, reader: InstanceId, target: InstanceId) -> Ty {
        if self.index.view(self.instances[target].template).is_async {
            Ty::BOTTOM
        } else {
            self.callee_throws(reader, target)
        }
    }

    pub(super) fn call_throws(&mut self, reader: InstanceId, call: CallTarget) -> Ty {
        match call.callee() {
            None => self.types.named(self.ctx, "Error"),
            Some(FunctionTarget::Direct(target) | FunctionTarget::Closure(target)) => {
                self.sync_throws(reader, target)
            }
            Some(FunctionTarget::Boxed(_)) => Ty::BOXED_REASON,
            Some(FunctionTarget::Dispatcher(helper)) => {
                let HelperSpec::Dispatcher { arms, .. } = self.helpers[helper].spec else {
                    unreachable!()
                };
                let mut reason = Ty::BOTTOM;
                for i in 0..self.dispatch_arms[arms].len() {
                    let target = self.dispatch_arms[arms][i].target;
                    let arm = self.sync_throws(reader, target);
                    reason = self.types.join_reasons(reason, arm);
                }
                reason
            }
        }
    }

    pub(super) fn caught_reason(&mut self, value: Ty) -> Option<Ty> {
        if let TyKind::Union(members) = self.types.kind(value) {
            let mut found = false;
            let mut joined = Ty::BOTTOM;
            for i in 0..self.types.ty_slice(members).len() {
                let ty = self.types.ty_slice(members)[i];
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
        self.raised = self.types.join_reasons(self.raised, reason);
        if self.raised == Ty::OPEN {
            self.observe_exception(self.raised);
        }
    }

    pub(super) fn evaluate_instance(&mut self, inst_id: InstanceId) -> Result<()> {
        debug_assert_eq!(self.raised, Ty::BOTTOM);
        self.evaluate_body(inst_id)?;
        let reason = std::mem::replace(&mut self.raised, Ty::BOTTOM);
        self.write_reason(self.instances[inst_id].throw_loc, reason);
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
        self.subscriptions.forget(inst_id);
        let inst = &self.instances[inst_id];
        let is_witness = inst.is_witness;
        let activation = inst.activation;
        let (template, receiver, return_loc, declared_result, args_ty) = (
            inst.template,
            inst.receiver,
            inst.return_loc,
            inst.declared_result,
            inst.args,
        );
        let view = self.index.view(template);
        if let TemplateKind::PromiseReject(site) = view.kind {
            let reason = self
                .types
                .tuple_slice(args_ty)
                .first()
                .copied()
                .unwrap_or(Ty::VOID);
            let payload = self.reject_handle(inst_id, inst.identity(), site.index, reason)?;
            self.instances[inst_id].reject_payload = payload;
            return Ok(());
        }
        if matches!(view.kind, TemplateKind::PromiseResolve(_)) {
            return Ok(());
        }
        // A generator resumes at its yield with the argument to Generator.throw.
        self.facts.throws_symbol |= view.generator_controls.is_some();
        if let TemplateKind::Builtin(builtin) = view.kind {
            self.subscriptions.read(inst_id, Fact::HasBoxedCall);
            if !self.facts.has_boxed_call {
                return Ok(());
            }
            use crate::engine::boundary::BoxedBuiltin as B;
            match builtin.action {
                B::Apply => {
                    self.demand_runtime(inst_id, Runtime::ArgumentList)?;
                }
                B::StringIterator => {
                    self.reflective_call(inst_id, Runtime::ToPrimitive, None)?;
                }
                _ => {}
            }
            return Ok(());
        }
        let mut s = EvalState::new(inst_id, receiver);
        s.contract_result = self.callback_results.get(&inst_id).map(|_| Ty::NEVER);

        for (p_idx, param) in view.params.iter().enumerate() {
            if let Some(local) = self.index.local_idx(param.id)
                && self.index.locals.rows[local]
                    .flags
                    .intersects(LocalFlags::OBSERVES_EXCEPTION)
                && let Some(&ty) = self.types.tuple_slice(args_ty).get(p_idx)
                && let Some(reason) = self.caught_reason(ty)
            {
                self.observe_exception(reason);
            }
            if let Some(default_expr) = &param.default {
                let incoming = self
                    .types
                    .tuple_slice(args_ty)
                    .get(p_idx)
                    .copied()
                    .unwrap_or(Ty::VOID);
                if self.types.may_be_undefined(incoming)
                    && let Some(ploc) = activation.locations().nth(p_idx)
                {
                    let def_ty = self.eval_expr(&mut s, default_expr)?;
                    // An annotated parameter is the context of its default.
                    let annotated = self.types.strip_nullish(self.facts[ploc]).0;
                    let def_ty = self
                        .contextual_array(default_expr, def_ty, annotated)
                        .unwrap_or(def_ty);
                    let norm = self
                        .types
                        .normalize_for_storage(self.ctx, self.decls, def_ty);
                    let mut read = |loc| {
                        self.subscriptions
                            .read_storage(&self.facts, Some(inst_id), loc)
                    };
                    if matches!(default_expr, Expr::Undefined) {
                        if !is_witness {
                            self.write_loc(ploc, Ty::VOID);
                        }
                    } else if !self.types.is_open_with(norm, &mut read, &self.dict_reads)
                        || self.types.is_open(self.facts[ploc])
                    {
                        self.write_loc(ploc, norm);
                    }
                }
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
        if let Some(declared) = declared_result.filter(|&ty| !self.types.annotates_function(ty)) {
            let result = if let TyKind::Promise(value, _) = self.types.kind(declared)
                && (view.is_async || s.has_return_value)
            {
                let reason = if view.is_async {
                    self.callee_throws(inst_id, inst_id)
                } else {
                    self.promise_reason(inst_id, s.returned)
                };
                self.types.promise_rejecting(value, reason)
            } else if !s.has_return_value && !falls_through {
                Ty::NEVER
            } else if !is_witness && !self.instances[inst_id].invocation.boxed() {
                self.preserve_returned_array_cells(declared, s.returned)
            } else {
                declared
            };
            self.write_loc(return_loc, result);
        } else {
            let mut result_ty = match (s.has_return_value, falls_through) {
                (true, true) => self.types.with_absences(s.returned, Absence::Undefined),
                (true, false) => s.returned,
                (false, true) => Ty::VOID,
                (false, false) => Ty::NEVER,
            };
            self.instances[inst_id].partial_record_result = (self.types.is_open(result_ty)
                && matches!(self.types.kind(result_ty), TyKind::Object { .. }))
            .then_some(result_ty);
            if view.is_async {
                result_ty = self.awaited_type(inst_id, result_ty);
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
        Some(
            if self.index.locals.rows[local]
                .flags
                .intersects(LocalFlags::SHARED)
            {
                self.read_loc(loc, inst)
            } else {
                self.facts[loc]
            },
        )
    }

    pub(super) fn write_local_value(
        &mut self,
        s: &mut EvalState<'h>,
        local: LocalIdx,
        value: Ty,
    ) -> Result<()> {
        let info = self.index.locals.rows[local];
        let value = if info.flags.contains(LocalFlags::DEFERRED)
            && info.flags.contains(LocalFlags::WRITTEN_FROM_CLOSURE)
            && self.types.has_func(value)
        {
            self.types.with_absences(value, Absence::Undefined)
        } else {
            value
        };
        if let Some(loc) = self.collapsed_locals[local] {
            self.write_loc(loc, value);
        }
        let loc = self.local_location(s.inst, local).ok_or_else(|| {
            perry_wit_diagnostics::internal!("missing storage for local {}", info.id)
        })?;
        if info.flags.intersects(LocalFlags::SHARED) {
            self.write_loc(loc, value);
        } else {
            s.local_changed |= self.facts.join(self.types, loc, value);
            self.absorb(loc, value);
        }
        Ok(())
    }

    pub(super) fn invalidate_conservative_cell(&mut self, ty: Ty) {
        let (stripped, _) = self.types.strip_nullish(ty);
        if let TyKind::Cell { loc, kind } = self.types.kind(stripped)
            && kind.is_conservative()
        {
            self.write_loc(loc, Ty::OPEN);
        }
    }

    pub(super) fn write_cell(&mut self, elem_loc: LocId, val_ty: Ty) {
        if val_ty == Ty::BOTTOM {
            return;
        }
        let root = self.facts.root(elem_loc);
        if self.facts.declared_arrays.contains(root.index()) {
            return;
        }
        let self_nested = self
            .types
            .contains_cell(val_ty, root, |loc| self.facts.resolve(loc));
        if self_nested {
            self.facts.self_nested.insert(root.index());
        }
        let next = if self_nested || self.types.is_open(val_ty) {
            Ty::OPEN
        } else {
            self.types
                .normalize_for_storage(self.ctx, self.decls, val_ty)
        };
        let stored = self.facts.resolve(root).1;
        if !self.is_shaped_as(next, stored) && !self.is_shaped_as(stored, next) {
            self.write_loc(elem_loc, next);
        }
    }

    pub(super) fn push_values(
        &mut self,
        inst: InstanceId,
        target: Ty,
        values: &[Expr],
        types: &[Ty],
    ) -> bool {
        let pushed = self.push_into_cells(target, types);
        self.coerce_array_write(inst, target, values, types);
        pushed
    }

    pub(super) fn push_into_cells(&mut self, stripped: Ty, vals: &[Ty]) -> bool {
        if let Some(loc) = self.types.array_storage_loc(stripped) {
            for &value in vals {
                self.write_cell(loc, value);
            }
            return true;
        }
        match self.types.kind(stripped) {
            TyKind::Cell { loc, .. } => {
                self.write_loc(loc, Ty::OPEN);
                true
            }
            TyKind::Union(span) => {
                let mut hit = false;
                for member in self.types.ty_slice(span).to_vec() {
                    if self.types.array_storage_loc(member).is_some() {
                        hit |= self.push_into_cells(member, vals);
                    }
                }
                hit
            }
            _ => false,
        }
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
            self.share_element_layouts(&[target, ty]);
            let source = self.resolve_cell_read(inst, ty);
            if let Some(element) = self.iterated_element_of(inst, source, value)? {
                self.push_into_cells(target, &[element]);
            }
        } else {
            self.push_values(inst, target, std::slice::from_ref(value), &[ty]);
        }
        Ok(())
    }

    pub(super) fn resolve_cell_read(&mut self, inst_id: InstanceId, ty: Ty) -> Ty {
        let (stripped, abs) = self.types.strip_nullish(ty);
        if let Some(loc) = self.types.array_storage_loc(stripped) {
            let elem = self.read_loc(loc, inst_id);
            if elem == Ty::BOTTOM {
                return Ty::BOTTOM;
            }
            let arr = self.types.array(elem);
            return self.types.with_absences(arr, abs);
        }
        match self.types.kind(stripped) {
            TyKind::Cell { loc, kind } => {
                let elem = self.read_loc(loc, inst_id);
                if kind.is_promise() {
                    if elem == Ty::BOTTOM {
                        return Ty::BOTTOM;
                    }
                    let reason = self.promise_reason(inst_id, stripped);
                    let p = self.types.promise_rejecting(elem, reason);
                    return self.types.with_absences(p, abs);
                }
                if self
                    .types
                    .is_valid_dict_value(elem, self.dict_reads.contains(loc.index()))
                {
                    let obj = self.types.object(&[], Some(elem));
                    return self.types.with_absences(obj, abs);
                }
                // Function objects and dynamic values, which no dictionary holds, read as
                // dynamic values; others stay unknown.
                if elem == Ty::DYNAMIC || self.types.is_function_set(elem) {
                    Ty::DYNAMIC
                } else {
                    Ty::OPEN
                }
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
                self.share_element_layouts(&members);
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

    pub(super) fn propagate_writes(&mut self, caller: InstanceId, callee: InstanceId) {
        if let Ok([caller, callee]) = self
            .inst_written
            .as_mut_slice()
            .get_disjoint_mut([caller.index(), callee.index()])
        {
            caller.union_with(callee);
        }
    }

    pub(super) fn mark_written(&mut self, inst_id: InstanceId, local: LocalIdx) {
        let mut cursor = Some(inst_id);
        while let Some(cur) = cursor {
            self.inst_written[cur].insert(local.index());
            cursor = self.instances[cur].capture_owner.instance();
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
        if matches!(res, SiteResolution::DynamicMember(_)) {
            self.raise_type(Ty::BOXED_REASON);
        }
        let Some(site) = self.index.expressions.index(expr) else {
            panic!("a resolved expression outside the lexical site index");
        };
        self.inst_sites[inst]
            .entry(site, SiteEntry::default)
            .resolution = Some(res);
    }

    pub(super) fn eval_stmts(&mut self, s: &mut EvalState<'h>, stmts: &'h [Stmt]) -> Result<u8> {
        let depth = s.guards.depth();
        use crate::completion::*;
        let mut exits = FALLTHROUGH;
        let mut remaining = stmts;
        while exits & FALLTHROUGH != 0
            && let Some((stmt, rest)) = remaining.split_first()
        {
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
                    self.write_local_value(s, local, ty)?;
                    self.mark_written(s.inst, local);
                }
                remaining = tail;
            } else {
                exits = sequence(exits, self.eval_stmt(s, stmt)?);
                remaining = rest;
            }
        }
        s.guards.truncate(depth);
        Ok(exits)
    }

    pub(super) fn eval_stmt(&mut self, s: &mut EvalState<'h>, stmt: &'h Stmt) -> Result<u8> {
        use crate::completion::*;
        if let Some(body) = self.index.locals.dense_statements(stmt) {
            return self.eval_stmts(s, body);
        }
        match stmt {
            Stmt::Let { id, init, .. } => {
                let Some(lidx) = self.index.local_idx(*id) else {
                    if let Some(init) = init {
                        self.eval_expr(s, init)?;
                    }
                    return Ok(FALLTHROUGH);
                };
                let local = self.index.locals.rows[lidx];
                let init = self.index.locals.initializer(*id, init.as_ref());
                if local.flags.contains(LocalFlags::FOR_OF)
                    && let Some(source) = init
                {
                    let value = self.eval_expr(s, source)?;
                    let value = self.tuple_elements(s.inst, source, value);
                    let ty = self.resolve_cell_read(s.inst, value);
                    let item = if ty == Ty::BOTTOM {
                        ty
                    } else {
                        let elem = self
                            .iterated_element_of(s.inst, ty, source)?
                            .unwrap_or(Ty::OPEN);
                        self.element_read(s.inst, ty, elem)
                    };
                    self.mark_written(s.inst, lidx);
                    self.write_local_value(s, lidx, item)?;
                    return Ok(FALLTHROUGH);
                }
                let is_inferred = !local.flags.is_explicit();
                let is_deferred = local.flags.contains(LocalFlags::DEFERRED);
                let declared = local.declared;
                let declared = if !is_inferred {
                    let declared =
                        self.index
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
                    TyKind::Array(element) => {
                        matches!(self.types.kind(element), TyKind::Signature { .. })
                    }
                    _ => self.types.annotates_function(declared),
                };
                let needs_context = is_inferred
                    || self.types.is_open(declared)
                    || infer_functions
                    || evaluated_class
                    || regex && init.is_some();
                let defer_declared_array = !needs_context
                    && init.is_some()
                    && !self.types.annotates_function(declared)
                    && matches!(self.types.kind(declared), TyKind::Array(elem)
                        if elem != Ty::DYNAMIC
                            && self.types.integer_domain(self.ctx, self.decls, elem).is_none());
                let defer_declared_tuple = !needs_context
                    && init.is_some()
                    && !self.types.annotates_function(declared)
                    && matches!(self.types.kind(declared), TyKind::Tuple(_));
                if !needs_context && !defer_declared_array && !defer_declared_tuple {
                    self.write_local_value(s, lidx, declared)?;
                }
                let is_i64_cast = is_inferred
                    && self
                        .types
                        .integer_domain(self.ctx, self.decls, declared)
                        .is_some_and(|domain| domain.deref(self.ctx).width() == 64);
                if is_i64_cast {
                    self.write_local_value(s, lidx, declared)?;
                }

                if let Some(init_expr) = init {
                    // A bare `any[]`, written or such as HIR declares for the cell through which
                    // a class's own code reads the class, holds what code writes into it later.
                    let bare_array =
                        matches!(self.types.kind(declared), TyKind::Array(e) if e == Ty::OPEN);
                    if (!is_inferred
                        || local.flags.contains(LocalFlags::GENERATED)
                        || local.flags.contains(LocalFlags::ELEMENT_WRITTEN))
                        && bare_array
                        && let Expr::Array(items, _) = init_expr
                        && !items.is_empty()
                    {
                        let array = self.array_literal(s, init_expr, items, true)?;
                        self.write_local_value(s, lidx, array)?;
                        self.mark_written(s.inst, lidx);
                        return Ok(FALLTHROUGH);
                    }
                    let cell_kind = if matches!(init_expr, Expr::Array(items, _) if items.is_empty())
                    {
                        if is_inferred || infer_functions {
                            Some(CellKind::Array)
                        } else if bare_array {
                            Some(CellKind::LocalArray)
                        } else {
                            None
                        }
                    } else if needs_context
                        && !local.flags.contains(LocalFlags::REASSIGNED)
                        && self.index.is_empty_object_expr(init_expr)
                    {
                        // Functions written into it decide its values, which no dictionary holds.
                        if is_inferred || infer_functions {
                            self.write_local_value(s, lidx, Ty::DYNAMIC)?;
                            self.mark_written(s.inst, lidx);
                            return Ok(FALLTHROUGH);
                        }
                        Some(CellKind::Dict)
                    } else {
                        None
                    };
                    if let Some(kind) = cell_kind {
                        let cell = self.alloc_expr_cell(s.inst, init_expr, kind)?;
                        self.write_local_value(s, lidx, cell)?;
                        self.mark_written(s.inst, lidx);
                        return Ok(FALLTHROUGH);
                    }
                    let init_ty = if defer_declared_tuple
                        && let Expr::Array(items, _) = init_expr
                        && let TyKind::Tuple(expected) = self.types.kind(declared)
                        && items.len() == self.types.ty_slice(expected).len()
                    {
                        self.eval_tuple_literal(s, items, expected)?
                    } else if matches!(init_expr, Expr::MapNew)
                        && matches!(self.types.kind(declared), TyKind::Generic { .. })
                        && !self.types.is_open(declared)
                    {
                        self.instantiate_annotated_class(declared, 0, Some(s.inst))?
                    } else {
                        self.eval_expr(s, init_expr)?
                    };
                    let init_ty = if is_inferred && !local.flags.intersects(LocalFlags::WRITTEN) {
                        self.literal_type(init_expr).unwrap_or(init_ty)
                    } else {
                        init_ty
                    };
                    if !is_inferred
                        && let TyKind::Promise(expected_inner, _) = self.types.kind(declared)
                        && let TyKind::Cell {
                            loc,
                            kind: CellKind::Promise,
                        } = self.types.kind(init_ty)
                    {
                        self.constrain_promise_loc(loc, expected_inner);
                    }
                    if !matches!(init_expr, Expr::Undefined) {
                        self.mark_written(s.inst, lidx);
                    }
                    if matches!(self.types.kind(init_ty), TyKind::Func(_))
                        || self.is_tagged_func_union_in(init_ty, s.inst)
                    {
                        self.write_local_value(s, lidx, init_ty)?;
                    } else if !is_inferred
                        && let Some(promise) = self.contextual_promise(s.inst, declared, init_ty)
                    {
                        self.write_local_value(s, lidx, promise)?;
                    } else if defer_declared_tuple || defer_declared_array {
                        let current = self.read_local_value(s.inst, lidx);
                        let stored =
                            self.adopt_declared_storage(s.inst, current, declared, init_ty);
                        // An annotated tuple needs a common array layout only if it meets
                        // another list. Keep the allocation separate from its slot types.
                        let stored = if matches!(init_expr, Expr::Array(..))
                            && matches!(self.types.kind(stored), TyKind::Tuple(_))
                        {
                            let loc = current
                                .and_then(|ty| self.types.tuple_origin(ty))
                                .unwrap_or_else(|| self.facts.alloc(Ty::BOTTOM));
                            self.types.array_at(stored, loc)
                        } else {
                            stored
                        };
                        self.write_local_value(s, lidx, stored)?;
                    } else if !is_i64_cast && needs_context {
                        let is_kind = |t, k| matches!(self.types.kind(t), TyKind::Named(id) if perry_mir::ValueKind::builtin(id.get(self.ctx)) == Some(k));
                        let keep_declared = (init_ty == Ty::DYNAMIC
                            && (!is_inferred || local.flags.contains(LocalFlags::ASSERTED))
                            && !self.types.annotates_function(declared)
                            || regex && !matches!(self.types.kind(init_ty), TyKind::Regex(_))
                            || (is_kind(declared, perry_mir::ValueKind::Reader)
                                && !is_kind(init_ty, perry_mir::ValueKind::ByobReader)))
                            && !self.types.is_open(declared)
                            && !evaluated_class;
                        let stored = if keep_declared {
                            declared
                        } else if self.types.widened(init_ty) != init_ty
                            && !local.flags.intersects(LocalFlags::WRITTEN)
                        {
                            init_ty
                        } else if matches!(init_expr, Expr::Undefined) && is_deferred {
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
            Stmt::Expr(e) if crate::engine::boundary::inert(e) => {}
            Stmt::Expr(e) => {
                self.eval_expr(s, e)?;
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
                let mut ty = match (value, declared) {
                    (Some(Expr::Array(items, _)), Some(d))
                        if let TyKind::Tuple(expected) = self.types.kind(d)
                            && items.len() == self.types.ty_slice(expected).len() =>
                    {
                        self.eval_tuple_literal(s, items, expected)?
                    }
                    (Some(e), _) => self.eval_expr(s, e)?,
                    (None, _) => Ty::VOID,
                };
                if matches!(value, Some(Expr::Array(elements, _)) if elements.is_empty())
                    && let Some(list) = self.instances[s.inst].list_result
                {
                    ty = list;
                }
                if value
                    .as_ref()
                    .is_some_and(|expr| s.may_read_missing_element(expr))
                {
                    ty = self.types.with_absences(ty, Absence::Undefined);
                }
                if let (Some(e), Some(declared)) = (value, declared)
                    && let Some(collection) = self.contextual_collection(e, declared)
                {
                    ty = collection;
                }
                if let TyKind::Cell {
                    loc,
                    kind: CellKind::Dict,
                } = self.types.kind(ty)
                {
                    self.write_loc(loc, Ty::OPEN);
                    ty = self.types.object(&[], None);
                }
                if let Some(declared) = annotation
                    && let TyKind::Promise(expected_inner, _) = self.types.kind(declared)
                    && let TyKind::Cell {
                        loc,
                        kind: CellKind::Promise,
                    } = self.types.kind(ty)
                {
                    self.constrain_promise_loc(loc, expected_inner);
                }
                if self.instances[s.inst].is_witness {
                    self.observe_promise_rejections(s.inst, std::slice::from_ref(&ty));
                }
                if self.index.view(self.instances[s.inst].template).is_async {
                    // A returned Promise settles the outer Promise after the return leaves its try block.
                    let reason = self.promise_reason(s.inst, ty);
                    self.write_reason(self.instances[s.inst].throw_loc, reason);
                    ty = self.awaited_type(s.inst, ty);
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
                            let previous = self.read_loc(inst.return_loc, s.inst);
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
                if ty == Ty::BOTTOM && self.index.in_runtime(self.instances[s.inst].template) {
                    s.deferred = true;
                    return Ok(0);
                }
                let known = self.types.truth(self.ctx, ty, false);
                self.select(s.inst, condition, known.map(usize::from));
                let otherwise = else_branch.as_deref().unwrap_or(&[]);
                if let Some(truth) = known {
                    return self.eval_stmts(s, if truth { then_branch } else { otherwise });
                }
                let branch = s.guards.branch();
                s.guards.condition(condition, true);
                let previous = s.present_element;
                s.present_element = crate::narrowing::present_element(condition, then_branch);
                let then_flow = self.eval_stmts(s, then_branch)?;
                s.present_element = previous;
                let then_arm = s.guards.other_arm(branch);
                s.guards.condition(condition, false);
                let else_flow = self.eval_stmts(s, otherwise)?;
                let [then_reaches, else_reaches] =
                    [then_flow, else_flow].map(|flow| flow & FALLTHROUGH != 0);
                s.guards.join(branch, then_arm, then_reaches, else_reaches);
                return Ok(then_flow | else_flow);
            }
            Stmt::While { condition, body } => {
                self.invalidate_writes(s, body, [condition]);
                let depth = s.guards.depth();
                self.eval_expr(s, condition)?;
                s.guards.condition(condition, true);
                let flow = self.eval_stmts(s, body)?;
                s.guards.truncate(depth);
                return Ok(loop_exits(flow, matches!(condition, Expr::Bool(true))));
            }
            Stmt::DoWhile { condition, body } => {
                self.invalidate_writes(s, body, [condition]);
                let flow = self.eval_stmts(s, body)?;
                self.eval_expr(s, condition)?;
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
                self.invalidate_writes(
                    s,
                    body,
                    condition.as_ref().into_iter().chain(update.as_ref()),
                );
                let depth = s.guards.depth();
                if let Some(cond) = condition {
                    self.eval_expr(s, cond)?;
                    s.guards.condition(cond, true);
                }
                let flow = self.eval_stmts(s, body)?;
                s.guards.truncate(depth);
                if let Some(upd) = update {
                    self.eval_expr(s, upd)?;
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
                // An exception can leave the body or the handler anywhere, so the guards they
                // establish end with them.
                let depth = s.guards.depth();
                let before = std::mem::replace(&mut self.raised, Ty::BOTTOM);
                let mut exits = self.eval_stmts(s, body)?;
                s.guards.truncate(depth);
                if let Some(catch) = catch {
                    let thrown = std::mem::replace(&mut self.raised, Ty::BOTTOM);
                    // Native operations can throw without an explicit HIR call.
                    let native = self.types.named(self.ctx, "Error");
                    let reason = self.types.join_reasons(thrown, native);
                    if let Some((id, _)) = &catch.param {
                        s.guards.assign(*id);
                        if let Some(lidx) = self.index.local_idx(*id) {
                            if self.index.locals.rows[lidx]
                                .flags
                                .intersects(LocalFlags::OBSERVES_EXCEPTION)
                            {
                                self.observe_exception(reason);
                            }
                            let value = self.types.caught_value(reason);
                            self.write_local_value(s, lidx, value)?;
                        }
                    }
                    let caught = self.eval_stmts(s, &catch.body)?;
                    s.guards.truncate(depth);
                    // Perry's using finalizer rethrows the completion saved by this catch.
                    if finally.is_none() || !self.hir.declarations.using_sites.contains(byte_offset)
                    {
                        exits |= caught;
                    }
                }
                let protected = std::mem::replace(&mut self.raised, Ty::BOTTOM);
                let cleanup = match finally {
                    Some(finally) => self.eval_stmts(s, finally)?,
                    None => FALLTHROUGH,
                };
                self.raise_type(before);
                if cleanup & FALLTHROUGH != 0 {
                    self.raise_type(protected);
                }
                s.guards.truncate(depth);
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
                let depth = s.guards.depth();
                for (index, (case, entry)) in cases.iter().zip(entries).enumerate() {
                    let reachable = if case.test.is_none() {
                        default = true;
                        searching
                    } else {
                        entry
                    };
                    if reachable || exits & FALLTHROUGH != 0 {
                        s.guards.truncate(depth);
                        if exits & FALLTHROUGH == 0 {
                            s.guards.switch_case(discriminant, cases, index);
                        }
                        exits = sequence(exits | FALLTHROUGH, self.eval_stmts(s, &case.body)?);
                    }
                }
                s.guards.truncate(depth);
                if searching && !default || exits & BREAK != 0 {
                    exits |= FALLTHROUGH;
                }
                return Ok(exits & !BREAK);
            }
            Stmt::Labeled { body, .. } => {
                // A `break` reaches the end of the label before the guards that follow it.
                let depth = s.guards.depth();
                self.eval_stmt(s, body)?;
                s.guards.truncate(depth);
            }
            _ => {}
        }
        Ok(FALLTHROUGH)
    }

    /// Attach declared array or tuple element types onto tracked mutable array storage while
    /// preserving the backing `LocId` monotonically across solver waves.
    fn adopt_declared_storage(
        &mut self,
        inst: InstanceId,
        current: Option<Ty>,
        declared: Ty,
        init_ty: Ty,
    ) -> Ty {
        match (self.types.kind(declared), self.types.kind(init_ty)) {
            (TyKind::Array(decl_elem), _)
                if decl_elem != Ty::DYNAMIC
                    && self
                        .types
                        .integer_domain(self.ctx, self.decls, decl_elem)
                        .is_none() =>
            {
                let Some(loc) = self.types.array_storage_loc(init_ty) else {
                    return declared;
                };
                let resolved_init = self.resolve_cell_read(inst, init_ty);
                if self.types.contains_func(resolved_init) {
                    return declared;
                }
                let root = self.facts.root(loc);
                let existing = self.read_loc(loc, inst);
                let already_tracked = current
                    .and_then(|ty| self.types.array_storage_loc(ty))
                    .is_some_and(|prev| self.facts.root(prev) == root);
                let (decl_present, _) = self.types.strip_nullish(decl_elem);
                let (ex_present, ex_abs) = self.types.strip_nullish(existing);
                if self.types.kind(decl_present).nominal().is_some()
                    && (existing == Ty::BOTTOM || self.types.closed_record(ex_present).is_some())
                {
                    let target =
                        ex_abs.map_or(decl_elem, |abs| self.types.with_absences(decl_elem, abs));
                    self.facts.set(root, target);
                    self.facts.declared_arrays.insert(root.index());
                    self.types.tracked_array_ty(target, root)
                } else if already_tracked
                    || (existing != Ty::DYNAMIC
                        && self
                            .facts
                            .can_share_elements(self.types, decl_elem, existing))
                {
                    if !already_tracked {
                        self.facts.write(self.types, root, decl_elem);
                        self.facts.declared_arrays.insert(root.index());
                    }
                    self.types.tracked_array_ty(decl_elem, loc)
                } else {
                    declared
                }
            }
            (TyKind::Tuple(d_span), TyKind::Tuple(i_span))
                if self.types.ty_slice(d_span).len() == self.types.ty_slice(i_span).len() =>
            {
                let len = self.types.ty_slice(d_span).len();
                let current_slots = current.and_then(|ty| match self.types.kind(ty) {
                    TyKind::Tuple(span) if self.types.ty_slice(span).len() == len => Some(span),
                    _ => None,
                });
                let mut items = Vec::with_capacity(len);
                for index in 0..len {
                    let cur_slot = current_slots.map(|span| self.types.ty_slice(span)[index]);
                    let d = self.types.ty_slice(d_span)[index];
                    let i = self.types.ty_slice(i_span)[index];
                    items.push(self.adopt_declared_storage(inst, cur_slot, d, i));
                }
                let tuple = self.types.tuple(&items);
                match self.types.tuple_origin(init_ty) {
                    Some(loc) => self.types.array_at(tuple, loc),
                    None => tuple,
                }
            }
            _ => declared,
        }
    }

    pub(super) fn finish(self, init_inst: InstanceId) -> Solved {
        let mut live_helpers = BitSet::default();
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
            live_helpers.insert(id.index());
        });
        let writes = self.write_effects(init_inst, &live_instances);
        let present_builtins = self.present_builtins(&live_instances);
        let present_methods = self.present_methods();
        let facts = self.facts.finish();
        Solved {
            exception_displays: self.exception_displays,
            writes,
            resources: self.resources,
            init_inst,
            instances: self.instances,
            class_insts: self.class_insts,
            locations: facts.locations,
            field_locs: self.field_locs,
            boxed: self.boxed,
            boxed_templates: self.boxed_templates,
            dispatch_arms: self.dispatch_arms,
            helpers: self.helpers,
            collapsed_locals: self.collapsed_locals,
            inst_sites: self.inst_sites,
            live_instances,
            live_helpers,
            escaping_env_templates: facts.escaping_env_templates,
            boxed_locals: facts.boxed_locals,
            dict_reads: self.dict_reads,
            self_nested_locs: facts.self_nested_locs,
            sparse_writes: self.sparse_writes,
            flags: facts.flags,
            present_builtins,
            present_methods,
            generated_calls: self.generated_calls,
            init_calls: self.init_calls,
        }
    }

    /// Records a write of an element or of the length of `receiver`, which can leave holes in an
    /// array: a compiled one it may be, or one a dynamic value shows.
    pub(super) fn note_element_write(&mut self, receiver: Ty) {
        if self.type_may_be_array(receiver) {
            self.mark_sparse_writes();
        }
        if receiver == Ty::DYNAMIC {
            self.dynamic_element_writes = true;
            if self.facts.dynamic_arrays {
                self.mark_sparse_writes();
            }
        }
    }

    /// The element `elem` that a read of `ty` at an index gives: a hole reads as `undefined`
    /// once the program writes one to an array.
    pub(super) fn element_read(&mut self, inst: InstanceId, ty: Ty, elem: Ty) -> Ty {
        if !self.type_may_be_array(ty) || matches!(elem, Ty::DYNAMIC | Ty::OPEN) {
            return elem;
        }
        self.subscriptions.read(inst, Fact::SparseWrites);
        if self.hir.sparse_arrays || self.sparse_writes {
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

    /// The rejection of the global binding `property`, which HIR reads at `byte_offset`, as
    /// `role`.
    pub(super) fn unsupported_global(
        &self,
        s: &EvalState<'h>,
        property: &str,
        byte_offset: u32,
        role: &str,
    ) -> Diagnostic {
        let (name, span) = match self.hir.locations.member_text(byte_offset) {
            Some(text) => (text, self.hir.locations.member_span(byte_offset)),
            None => (
                property,
                self.hir
                    .locations
                    .offset_span(byte_offset, property.len() as u32),
            ),
        };
        let error = Diagnostic::unsupported(format!("global '{name}' is unsupported as {role}"))
            .with_fallback_span(span);
        self.annotate_expr_error(s, error, byte_offset)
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
