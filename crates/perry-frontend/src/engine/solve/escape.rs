//! Escaping closures, capture collapsing, function coercions, and error annotation.
use super::*;

impl Inference<'_> {
    pub(in crate::engine) fn closure_identity(
        &self,
        index: &ModuleIndex,
        owner: InstanceId,
        template: TemplateId,
    ) -> FuncIdentity {
        let instance = &self.instances[owner];
        let receiver = instance
            .receiver
            .filter(|_| index.view(template).captures_this);
        let capture_owner = if index.template_captures(template).is_empty() && receiver.is_none() {
            CaptureOwner::None
        } else if self.collapsed_closures.contains(template.index()) {
            CaptureOwner::Template(instance.template, receiver)
        } else {
            CaptureOwner::Instance(owner)
        };
        FuncIdentity {
            template,
            capture_owner,
        }
    }
}

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn closure_identity(
        &mut self,
        owner: InstanceId,
        template: TemplateId,
    ) -> FuncIdentity {
        let identity = self.state.closure_identity(self.index, owner, template);
        let CaptureOwner::Instance(_) = identity.capture_owner else {
            return identity;
        };
        let args = self.state.instances[owner].args;
        if self.types.contains_func_template(args, template, None)
            || self.index.template_captures(template).iter().any(|&id| {
                self.index
                    .local_idx(id)
                    .and_then(|local| self.read_local_value(owner, local))
                    .is_some_and(|ty| {
                        self.types.contains_func_template(
                            ty,
                            template,
                            Some(identity.capture_owner),
                        )
                    })
            })
        {
            self.collapse_closure(template, self.state.instances[owner].template);
            return self.state.closure_identity(self.index, owner, template);
        }
        identity
    }

    pub(super) fn collapse_closure(&mut self, tid: TemplateId, owner_tid: TemplateId) {
        if !self.state.collapsed_closures.insert(tid.index()) {
            return;
        }
        let caps: Vec<LocalId> = self.index.template_captures(tid).to_vec();
        for cap_id in caps {
            let Some(lidx) = self.index.local_idx(cap_id) else {
                continue;
            };
            let local = self.index.locals.rows[lidx];
            if local.flags.contains(LocalFlags::MODULE) {
                continue;
            }
            let cloc = *self.state.collapsed_locals[lidx]
                .get_or_insert_with(|| self.state.facts.alloc(Ty::BOTTOM));
            for (id, inst) in self.state.instances.iter_enumerated() {
                if inst.template == local.owner
                    && !self.state.inst_superseded.contains(id.index())
                    && let Some(loc) = CaptureOwner::Instance(id).location(
                        &self.state.instances,
                        local,
                        Some(cloc),
                    )
                {
                    self.state
                        .facts
                        .write(self.types, cloc, self.state.facts[loc]);
                }
            }
        }
        let owners: Vec<InstanceId> = self
            .state
            .instances
            .iter_enumerated()
            .filter_map(|(id, inst)| {
                (!self.state.inst_superseded.contains(id.index()) && inst.template == owner_tid)
                    .then_some(id)
            })
            .collect();
        for id in owners {
            self.enqueue(id);
        }
    }

    pub(super) fn is_escaping_env(&mut self, tid: TemplateId, reader: InstanceId) -> bool {
        if let Some(subscriptions) = &mut self.subscriptions {
            subscriptions.read(reader, Fact::Escape(tid));
        }
        self.state.facts.escaping.contains(tid.index())
    }

    fn track_function_escapes(&mut self, ty: Ty, reader: InstanceId) {
        let Some(subscriptions) = &mut self.subscriptions else {
            return;
        };
        for id in self.types.func_members(&ty) {
            subscriptions.read(reader, Fact::Escape(id.template));
        }
    }

    pub(super) fn is_tagged_func_union_in(&mut self, ty: Ty, reader: InstanceId) -> bool {
        if !matches!(self.types.kind(ty), TyKind::Union(_)) {
            return false;
        }
        self.track_function_escapes(ty, reader);
        self.types.is_tagged_func_union(
            ty,
            &self.index.capture_free_templates,
            &self.state.facts.escaping,
        )
    }

    pub(super) fn mark_escaping_env(&mut self, ty: Ty) {
        for identity in self.types.func_members(&ty) {
            self.state.facts.escape(self.index, identity);
        }
    }

    /// Functions reachable through a dynamic value must be boxed at their definitions.
    pub(super) fn make_dynamic(&mut self, ty: Ty) {
        self.state
            .facts
            .make_dynamic(self.types, self.index, &self.state.class_insts, ty);
    }

    pub(super) fn record_operand_use(&mut self, inst_id: InstanceId, expr: &Expr, c: OperandUse) {
        if let Some(site) = self.index.expressions.index(expr) {
            self.state.inst_sites[inst_id]
                .entry(site, SiteEntry::default)
                .operand = Some(c);
        } else {
            debug_assert!(false, "unindexed operand");
        }
    }

    pub(super) fn clear_site(&mut self, inst: InstanceId, expr: &Expr) {
        if let Some(site) = self.index.expressions.index(expr)
            && let Some(entry) = self.state.inst_sites[inst].get_mut(site)
        {
            entry.resolution = None;
        }
    }

    pub(super) fn coerce_array_write(
        &mut self,
        inst_id: InstanceId,
        arr_def: Ty,
        args: &[Expr],
        arg_tys: &[Ty],
    ) {
        for &at in arg_tys {
            self.mark_escaping_env(at);
        }
        let array = self.resolve_cell_read(inst_id, arr_def);
        let TyKind::Array(elem_ty) = self.types.kind(array) else {
            return;
        };
        if self
            .types
            .is_zero_sized_func(elem_ty, &self.index.capture_free_templates)
        {
            for a in args {
                self.record_operand_use(inst_id, a, OperandUse::Value(ValueCoercion::Zero));
            }
        } else {
            self.coerce_arguments(inst_id, args, arg_tys, elem_ty);
        }
    }

    pub(super) fn coerce_arguments(
        &mut self,
        inst: InstanceId,
        args: &[Expr],
        types: &[Ty],
        destination: Ty,
    ) {
        for (expr, &ty) in args.iter().zip(types) {
            self.record_coercion(inst, expr, ty, destination);
        }
    }

    pub(super) fn record_coercion(
        &mut self,
        inst_id: InstanceId,
        expr: &Expr,
        src_ty: Ty,
        dst_ty: Ty,
    ) {
        if let Some(id) = self.index.expressions.index(expr)
            && let Some(entry) = self.state.inst_sites[inst_id].get_mut(id)
            && matches!(entry.operand, Some(OperandUse::Value(_)))
        {
            entry.operand = None;
        }
        if dst_ty == Ty::DYNAMIC
            && let TyKind::Cell { loc, kind } = self.types.kind(src_ty)
            && kind.is_array()
        {
            self.write_cell(loc, Ty::DYNAMIC);
        }
        if src_ty == Ty::BOTTOM
            || !(dst_ty == Ty::DYNAMIC || matches!(self.types.kind(dst_ty), TyKind::Union(_)))
        {
            return;
        }
        self.track_function_escapes(dst_ty, inst_id);
        self.track_function_escapes(src_ty, inst_id);
        if dst_ty == Ty::DYNAMIC {
            self.make_dynamic(src_ty);
        } else if let Some(conversion) = ValueCoercion::into_union(
            self.types,
            src_ty,
            dst_ty,
            &self.index.capture_free_templates,
            &self.state.facts.escaping,
        ) && !matches!(expr, Expr::Conditional { .. } | Expr::Logical { .. })
        {
            self.record_operand_use(inst_id, expr, OperandUse::Value(conversion));
        }
    }

    fn annotate_inst_error(
        &self,
        inst_id: InstanceId,
        mut err: Diagnostic,
        byte_offset: u32,
        span: Option<swc_common::Span>,
    ) -> Diagnostic {
        if hir_compat::has_source_offset(byte_offset) {
            err = self.hir.locations.annotate_call(err, byte_offset);
        } else if let Some(sp) = span {
            err = self.hir.locations.annotate(err, sp);
        } else if let Some(sp) = self
            .hir
            .locations
            .function_span(&self.index.view(self.state.instances[inst_id].template).name)
        {
            err = err.with_span(sp);
        }
        attach_inst_chain(
            &self.state.instances,
            self.index,
            &self.hir.locations,
            err,
            inst_id,
        )
    }

    pub(super) fn annotate_expr_error(
        &self,
        s: &EvalState<'h>,
        err: Diagnostic,
        byte_offset: u32,
    ) -> Diagnostic {
        self.annotate_inst_error(s.inst, err, byte_offset, s.current_span)
    }

    pub(super) fn escaping_type(&mut self, reader: InstanceId, ty: Ty) -> Ty {
        self.mark_escaping_env(ty);
        let alternatives = self.types.alternatives(&ty);
        let mixed_class = alternatives
            .iter()
            .any(|&t| matches!(self.types.kind(t), TyKind::ClassInst(_)))
            && alternatives
                .iter()
                .filter(|&&t| t != Ty::NULL && t != Ty::VOID)
                .count()
                > 1;
        if mixed_class
            || (matches!(self.types.kind(ty), TyKind::Union(_))
                && self.types.has_func(ty)
                && !self.is_tagged_func_union_in(ty, reader))
        {
            self.make_dynamic(ty);
            Ty::DYNAMIC
        } else {
            ty
        }
    }
}

impl Facts {
    fn escape(&mut self, index: &ModuleIndex<'_>, identity: FuncIdentity) {
        let template = identity.template;
        if identity.capture_owner.is_none()
            && index.capture_free_templates.contains(template.index())
            || !self.escaping.insert(template.index())
        {
            return;
        }
        self.mark(Fact::Escape(template));
        for &id in index.template_captures(template) {
            if let Some(local) = index.local_idx(id) {
                let flags = index.locals.rows[local].flags;
                if !flags.contains(LocalFlags::MODULE)
                    && flags.intersects(LocalFlags::BOXED_TRIGGER)
                {
                    self.boxed_locals.insert(local.index());
                }
            }
        }
    }

    fn make_dynamic(
        &mut self,
        types: &TypeTable,
        index: &ModuleIndex<'_>,
        classes: &IdxVec<ClassInstId, ClassInst>,
        ty: Ty,
    ) {
        for &alternative in types.alternatives(&ty) {
            let template = match types.kind(alternative) {
                TyKind::Object { props, index: None } => {
                    for field in types.object_slice(props) {
                        self.make_dynamic(types, index, classes, field.ty);
                    }
                    continue;
                }
                TyKind::Func(identity) => {
                    self.escape(index, identity);
                    Some(identity.template)
                }
                TyKind::ClassInst(id) => index.class(classes[id].class).identity_template(),
                TyKind::ClassConstructor(id) => index.class(id).identity_template(),
                _ => continue,
            };
            if let Some(template) = template
                && self.dynamic.insert(template.index())
            {
                self.mark(Fact::Dynamic(template));
            }
        }
    }
}
