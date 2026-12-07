//! Statement, instance, local-slot, cell, and finalization logic for solver instances.
use super::*;
use crate::completion::FALLTHROUGH;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn evaluate_instance(&mut self, inst_id: InstanceId) -> Result<()> {
        self.subscriptions.forget(inst_id);
        let inst = &self.instances[inst_id];
        let is_witness = inst.is_witness;
        let activation = inst.activation;
        let (template, receiver, return_loc, has_explicit_return, args_ty) = (
            inst.template,
            inst.receiver,
            inst.return_loc,
            inst.has_explicit_return,
            inst.args,
        );
        let view = self.index.view(template);
        if matches!(
            view.kind,
            TemplateKind::PromiseResolve(_) | TemplateKind::PromiseReject(_)
        ) {
            return Ok(());
        }
        if let TemplateKind::Builtin(builtin) = view.kind {
            self.subscriptions.read(inst_id, Fact::HasBoxedCall);
            if !self.facts.has_boxed_call {
                return Ok(());
            }
            use crate::engine::boundary::BoxedBuiltin::*;
            match builtin.action {
                Apply => {
                    self.demand_runtime(inst_id, Runtime::ArgumentList)?;
                }
                IterNext(0) => {
                    self.demand_runtime(inst_id, Runtime::ArrayIterLength)?;
                    self.demand_runtime(inst_id, Runtime::ArrayIterValue)?;
                }
                Intrinsic(op, _) => {
                    if let Some(rt) = Runtime::for_intrinsic(op) {
                        self.demand_guest_runtime(inst_id, rt)?;
                    }
                    if matches!(
                        op,
                        perry_mir::Intrinsic::JsonString
                            | perry_mir::Intrinsic::JsonToNumber
                            | perry_mir::Intrinsic::JsonNumberCall
                            | perry_mir::Intrinsic::JsonDisplay
                            | perry_mir::Intrinsic::JsonPropertyKey
                    ) {
                        self.demand_guest_runtime(inst_id, Runtime::ToPrimitive)?;
                    }
                    if op == perry_mir::Intrinsic::JsonObjectToString {
                        self.demand_guest_runtime(inst_id, Runtime::ToStringTag)?;
                    }
                }
                Method(method) => {
                    self.demand_guest_runtime(inst_id, Runtime::ToPrimitive)?;
                    if method == crate::methods::Method::ArrayJoin {
                        self.demand_guest_runtime(inst_id, Runtime::Join)?;
                    }
                }
                StringIterator | Array | MapArray => {
                    self.demand_guest_runtime(inst_id, Runtime::ToPrimitive)?;
                }
                _ => {}
            }
            return Ok(());
        }
        let mut s = EvalState::new(inst_id, receiver);

        for (p_idx, param) in view.params.iter().enumerate() {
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
                    let norm = self
                        .types
                        .normalize_for_storage(self.ctx, self.decls, def_ty);
                    if matches!(default_expr, Expr::Undefined) {
                        if !is_witness {
                            self.write_loc(ploc, Ty::VOID);
                        }
                    } else if !self.types.is_open_with(
                        norm,
                        |loc| self.facts.resolve(loc),
                        &self.dict_reads,
                    ) || self.types.is_open(self.facts[ploc])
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
        if s.local_changed {
            self.enqueue(inst_id);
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
        if !has_explicit_return {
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
                    return Ok(());
                }
                result_ty = self.types.promise(result_ty);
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
        let self_nested = self
            .types
            .contains_cell(val_ty, root, |loc| self.facts.resolve(loc));
        if self_nested {
            self.facts.self_nested.insert(root.index());
        }
        let next = if self_nested || self.types.has_nested_unresolved(val_ty, false) {
            Ty::OPEN
        } else {
            self.types
                .normalize_for_storage(self.ctx, self.decls, val_ty)
        };
        self.write_loc(elem_loc, next);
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
        match self.types.kind(stripped) {
            TyKind::Cell { loc, kind } => {
                if kind.is_array() {
                    for &a in vals {
                        self.write_cell(loc, a);
                    }
                } else {
                    self.write_loc(loc, Ty::OPEN);
                }
                true
            }
            TyKind::Union(span) => {
                let mut hit = false;
                for member in self.types.ty_slice(span).to_vec() {
                    if matches!(self.types.kind(member), TyKind::Cell { kind, .. } if kind.is_array())
                    {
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
    ) {
        if spread {
            self.share_element_layouts(&[target, ty]);
            let source = self.resolve_cell_read(inst, ty);
            if let Some(element) = self.iterated_element_of(inst, source) {
                self.push_into_cells(target, &[element]);
            }
        } else {
            self.push_values(inst, target, std::slice::from_ref(value), &[ty]);
        }
    }

    pub(super) fn write_cell_indexed(&mut self, obj_def: Ty, idx_ty: Ty, val_ty: Ty) {
        match self.types.kind(obj_def) {
            TyKind::Union(span) => {
                for member in self.types.ty_slice(span).to_vec() {
                    self.write_cell_indexed(member, idx_ty, val_ty);
                }
            }
            TyKind::Cell { loc, kind } => {
                if kind.accepts_index(self.types.widened(idx_ty)) {
                    self.write_cell(loc, val_ty);
                } else if idx_ty != Ty::BOTTOM {
                    self.write_loc(loc, Ty::OPEN);
                }
            }
            _ => {}
        }
    }

    pub(super) fn awaited_type(&mut self, inst: InstanceId, ty: Ty) -> Ty {
        match self.types.kind(ty) {
            TyKind::Promise(value) => self.awaited_type(inst, value),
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

    pub(super) fn resolve_cell_read(&mut self, inst_id: InstanceId, ty: Ty) -> Ty {
        let (stripped, abs) = self.types.strip_nullish(ty);
        match self.types.kind(stripped) {
            TyKind::Cell { loc, kind } => {
                let elem = self.read_loc(loc, inst_id);
                if kind.is_array() {
                    if elem == Ty::BOTTOM {
                        return Ty::BOTTOM;
                    }
                    let arr = self.types.array(elem);
                    return self.types.with_absences(arr, abs);
                }
                if kind.is_promise() {
                    if elem == Ty::BOTTOM {
                        return Ty::BOTTOM;
                    }
                    let p = self.types.promise(elem);
                    return self.types.with_absences(p, abs);
                }
                if self
                    .types
                    .is_valid_dict_value(elem, self.dict_reads.contains(loc.index()))
                {
                    let obj = self.types.object(&[], Some(elem));
                    return self.types.with_absences(obj, abs);
                }
                Ty::OPEN
            }
            TyKind::Union(span) => {
                let members = self.types.ty_slice(span);
                if !members
                    .iter()
                    .any(|&m| matches!(self.types.kind(m), TyKind::Cell { .. }))
                {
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
                    let ty = self.resolve_cell_read(s.inst, value);
                    let item = if ty == Ty::BOTTOM {
                        ty
                    } else {
                        let mut elem = self.iterated_element_of(s.inst, ty).unwrap_or(Ty::OPEN);
                        if self.type_may_be_array(ty) && elem != Ty::DYNAMIC && elem != Ty::OPEN {
                            self.subscriptions.read(s.inst, Fact::SparseWrites);
                            if self.hir.sparse_arrays || self.sparse_writes {
                                elem = self.types.with_absences(elem, Absence::Undefined);
                            }
                        }
                        elem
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
                let needs_context =
                    is_inferred || self.types.is_open(declared) || regex && init.is_some();
                if !needs_context {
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
                    let cell_kind = if matches!(init_expr, Expr::Array(items, _) if items.is_empty())
                    {
                        if is_inferred {
                            Some(CellKind::Array)
                        } else if matches!(self.types.kind(declared), TyKind::Array(e) if e == Ty::OPEN)
                        {
                            Some(CellKind::LocalArray)
                        } else {
                            None
                        }
                    } else if needs_context
                        && !local.flags.contains(LocalFlags::REASSIGNED)
                        && self.index.is_empty_object_expr(init_expr)
                    {
                        if is_inferred {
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
                    let init_ty = if matches!(init_expr, Expr::MapNew)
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
                        && let TyKind::Promise(expected_inner) = self.types.kind(declared)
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
                    } else if !is_i64_cast && needs_context {
                        let is_kind = |t, k| matches!(self.types.kind(t), TyKind::Named(id) if crate::methods::Kind::builtin(id.get(self.ctx)) == Some(k));
                        let keep_declared = (init_ty == Ty::DYNAMIC
                            && (!is_inferred || local.flags.contains(LocalFlags::ASSERTED))
                            && !matches!(self.types.kind(declared), TyKind::Signature { .. })
                            || regex && !matches!(self.types.kind(init_ty), TyKind::Regex(_))
                            || (is_kind(declared, crate::methods::Kind::Reader)
                                && !is_kind(init_ty, crate::methods::Kind::ByobReader)))
                            && !self.types.is_open(declared);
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
                // A caught value is dynamic.
                let thrown = self.eval_expr(s, e)?;
                self.make_dynamic(thrown);
                return Ok(0);
            }
            Stmt::Break => return Ok(BREAK),
            Stmt::Continue => return Ok(CONTINUE),
            Stmt::LabeledBreak(_) | Stmt::LabeledContinue(_) => return Ok(LABELLED),
            Stmt::Expr(e) => {
                self.eval_expr(s, e)?;
            }
            Stmt::Return(value, _) => {
                s.has_return_value = true;
                let mut ty = match value {
                    Some(e) => self.eval_expr(s, e)?,
                    None => Ty::VOID,
                };
                if matches!(value, Some(Expr::Array(elements, _)) if elements.is_empty())
                    && let Some(list) = self.instances[s.inst].list_result
                {
                    ty = list;
                }
                if let TyKind::Cell {
                    loc,
                    kind: CellKind::Dict,
                } = self.types.kind(ty)
                {
                    self.write_loc(loc, Ty::OPEN);
                    ty = self.types.object(&[], None);
                }
                if let Some(inst) = self.instances.get(s.inst)
                    && inst.has_explicit_return
                    && let TyKind::Promise(expected_inner) =
                        self.types.kind(self.facts[inst.return_loc])
                    && let TyKind::Cell {
                        loc,
                        kind: CellKind::Promise,
                    } = self.types.kind(ty)
                {
                    self.constrain_promise_loc(loc, expected_inner);
                }
                if self.index.view(self.instances[s.inst].template).is_async {
                    ty = self.awaited_type(s.inst, ty);
                }
                let norm = self.types.normalize_for_storage(self.ctx, self.decls, ty);
                let norm = self.escaping_type(s.inst, norm);
                s.returned = self.types.join(s.returned, norm);
                s.returned = self.escaping_type(s.inst, s.returned);
                if let Some(e) = value {
                    let inst = &self.instances[s.inst];
                    let dst = if inst.invocation == Invocation::Boxed {
                        Ty::DYNAMIC
                    } else {
                        self.types.join(self.facts[inst.return_loc], s.returned)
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
                let known = self.types.truth(self.ctx, ty, false);
                self.select(s.inst, condition, known.map(usize::from));
                let otherwise = else_branch.as_deref().unwrap_or(&[]);
                if let Some(truth) = known {
                    return self.eval_stmts(s, if truth { then_branch } else { otherwise });
                }
                let branch = s.guards.branch();
                s.guards.condition(condition, true);
                let then_flow = self.eval_stmts(s, then_branch)?;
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
                let mut exits = self.eval_stmts(s, body)?;
                s.guards.truncate(depth);
                if let Some(catch) = catch {
                    if let Some((id, _)) = &catch.param {
                        s.guards.assign(*id);
                        if let Some(lidx) = self.index.local_idx(*id) {
                            let err_ty = self.types.named(self.ctx, "Error");
                            self.write_local_value(s, lidx, err_ty)?;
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
                let cleanup = match finally {
                    Some(finally) => self.eval_stmts(s, finally)?,
                    None => FALLTHROUGH,
                };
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

    pub(super) fn finish(self, init_inst: InstanceId) -> Solved {
        let mut live_helpers = BitSet::default();
        let live_instances = self.live_instances(|id| {
            live_helpers.insert(id.index());
        });
        let writes = self.write_effects(init_inst, &live_instances);
        let facts = self.facts.finish();
        Solved {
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
            reads_function_name: facts.reads_function_name,
            reads_function_length: facts.reads_function_length,
            mutates_builtin_proto: facts.mutates_builtin_proto,
            mutates_iterator: facts.mutates_iterator,
            uses_global_this: facts.uses_global_this,
            reads_to_string_tag: facts.reads_to_string_tag,
            runtime_demand: self.runtime_demand,
            runtime: self.runtime,
        }
    }

    pub(super) fn type_may_be_array(&self, ty: Ty) -> bool {
        self.types
            .alternatives(&ty)
            .iter()
            .any(|&member| self.types.is_array_test(self.ctx, member) == Some(true))
    }

    pub(super) fn type_may_be_iterable_override(&self, ty: Ty) -> bool {
        self.types.alternatives(&ty).iter().any(|&member| {
            self.types.is_array_test(self.ctx, member) == Some(true)
                || matches!(
                    self.types.kind(member),
                    TyKind::Generic { base, .. }
                        if matches!(base.get(self.ctx).as_str(), "Map" | "Set")
                )
        })
    }

    pub(super) fn unsupported_global_value(
        &self,
        s: &EvalState<'h>,
        property: &str,
        byte_offset: u32,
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
        let error = Diagnostic::unsupported(format!("global '{name}' is unsupported as a value"))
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
