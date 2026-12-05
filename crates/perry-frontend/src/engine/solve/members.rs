//! Property access, class fields, object spreads, collections, and function comparisons.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_children(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        evaluated: Option<&Expr>,
    ) -> Result<()> {
        let mut result = Ok(());
        perry_hir::walker::walk_expr_children(expr, &mut |child| {
            if result.is_ok() && !evaluated.is_some_and(|e| std::ptr::eq(e, child)) {
                result = self.eval_expr(s, child).map(drop);
            }
        });
        result
    }

    pub(super) fn assign_property(
        &mut self,
        s: &EvalState<'h>,
        site: &'h Expr,
        obj_def: Ty,
        property: &str,
        value: &'h Expr,
        val_ty: Ty,
    ) -> Result<()> {
        let val_ty = self.escaping_type(s.inst, val_ty);
        let field_ty = match self.types.kind(obj_def) {
            TyKind::Object { .. } => {
                let declared =
                    builtins::property_type(self.ctx, self.decls, self.types, obj_def, property);
                let touches_func =
                    self.types.has_func(val_ty) || declared.is_some_and(|p| self.types.has_func(p));
                if touches_func
                    && val_ty != Ty::BOTTOM
                    && !declared.is_some_and(|p| self.types.accepts(p, val_ty))
                {
                    let err = Diagnostic::unsupported(format!(
                        "reassigning function property '{property}' on an object literal is not supported yet"
                    ));
                    return Err(self.annotate_expr_error(s, err, 0));
                }
                declared.unwrap_or(val_ty)
            }
            TyKind::ClassInst(class) => {
                if let Some(loc) = self.class_field_loc(class, property) {
                    self.write_class_field(s.inst, class, loc, value, val_ty)
                } else if val_ty != Ty::BOTTOM
                    && let Some(setter) =
                        self.request_accessor(s.inst, class, property, Some(val_ty))?
                {
                    self.record_site(s.inst, site, SiteResolution::WriteMember(setter));
                    return Ok(());
                } else {
                    self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                    self.record_coercion(s.inst, value, val_ty, Ty::DYNAMIC);
                    return Ok(());
                }
            }
            _ => val_ty,
        };
        if self
            .types
            .is_zero_sized_func(field_ty, &self.index.capture_free_templates)
        {
            self.record_site(s.inst, site, SiteResolution::ZeroSizedFieldSet);
        } else {
            self.clear_site(s.inst, site);
            self.record_coercion(s.inst, value, val_ty, field_ty);
        }
        Ok(())
    }

    pub(super) fn write_class_field(
        &mut self,
        inst_id: InstanceId,
        class: ClassInstId,
        loc: LocId,
        value: &Expr,
        ty: Ty,
    ) -> Ty {
        let existing = self.state.facts[loc];
        let mut storage = self.types.normalize_for_storage(self.ctx, self.decls, ty);
        if matches!(value, Expr::Array(items, _) if items.is_empty())
            && let TyKind::Cell { loc: element, .. } = self.types.kind(ty)
        {
            match self.types.kind(existing) {
                TyKind::Cell { loc: prior, kind } if kind.is_array() => {
                    self.state.facts.share_elements(self.types, prior, element);
                    storage = existing;
                }
                TyKind::Array(declared) => {
                    self.write_cell(element, declared);
                    storage = existing;
                }
                _ => {}
            }
        }
        if !self.types.is_open(storage) || self.types.is_open(existing) {
            self.write_loc(loc, storage);
        }
        if self
            .index
            .class(self.state.class_insts[class].class)
            .identity_template()
            .is_some_and(|template| self.is_dynamic(template, inst_id))
        {
            self.record_coercion(inst_id, value, ty, Ty::DYNAMIC);
        }
        self.read_loc(loc, inst_id)
    }

    pub(super) fn request_accessor(
        &mut self,
        caller: InstanceId,
        receiver: ClassInstId,
        property: &str,
        assigned: Option<Ty>,
    ) -> Result<Option<InstanceId>> {
        let kind = if assigned.is_some() {
            MemberKind::Setter
        } else {
            MemberKind::Getter
        };
        let Some(template) =
            self.index
                .prototype_member(self.state.class_insts[receiver].class, property, kind)
        else {
            return Ok(None);
        };
        self.request_instance(
            InstanceReq::new(template, assigned.as_slice(), Some(caller))
                .receiver(Some(Receiver::Class(receiver))),
        )
        .map(Some)
    }

    pub(super) fn eval_local_set(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        id: LocalId,
        value: &'h Expr,
    ) -> Result<Ty> {
        if self.index.locals.is_release(expr) {
            return Ok(Ty::VOID);
        }
        let val_ty = self.eval_expr(s, value)?;
        self.clear_site(s.inst, expr);
        let mut assignment = None;
        if let Some(lidx) = self.index.local_idx(id) {
            if let Some(existing) = self.read_local_value(s.inst, lidx) {
                let flags = self.index.locals.rows[lidx].flags;
                if matches!(self.types.kind(existing), TyKind::Func(_))
                    || self.is_tagged_func_union_in(existing, s.inst)
                {
                    let val_ty = self.escaping_type(s.inst, val_ty);
                    let joined = self.types.join(existing, val_ty);
                    let joined = self.escaping_type(s.inst, joined);
                    self.write_local_value(s, lidx, joined)?;
                } else if let TyKind::Cell { loc, kind } = self.types.kind(existing) {
                    if kind.is_array() {
                        let (def, _) = self.types.strip_nullish(val_ty);
                        match self.types.kind(def) {
                            TyKind::Array(elem) => self.write_cell(loc, elem),
                            TyKind::Cell { loc: src, kind: sk } if sk.is_array() => {
                                let elem = self.read_loc(src, s.inst);
                                self.write_cell(loc, elem);
                            }
                            _ if val_ty != Ty::BOTTOM => {
                                self.write_loc(loc, Ty::OPEN);
                            }
                            _ => {}
                        }
                    } else {
                        self.write_loc(loc, Ty::OPEN);
                    }
                } else if flags.is_explicit()
                    && !flags.contains(LocalFlags::PARAM)
                    && [Ty::OPEN, Ty::DYNAMIC].contains(&self.index.locals.rows[lidx].declared)
                {
                    // An `any` or `unknown` binding keeps its first value's type until a
                    // write of another type makes it hold dynamic values.
                    if val_ty != Ty::BOTTOM
                        && self.types.widened(val_ty) != self.types.widened(existing)
                    {
                        self.write_local_value(s, lidx, Ty::DYNAMIC)?;
                    }
                } else if (!flags.is_explicit()
                    && flags.intersects(LocalFlags::DEFERRED_OR_NULLISH))
                    || (flags.contains(LocalFlags::PARAM)
                        && !flags.contains(LocalFlags::PARAM_ANNOTATED))
                    || self.types.is_open(existing)
                    || matches!(self.types.kind(existing), TyKind::Regex(_))
                {
                    let val_ty = self.escaping_type(s.inst, val_ty);
                    let norm = self
                        .types
                        .normalize_for_storage(self.ctx, self.decls, val_ty);
                    self.write_local_value(s, lidx, norm)?;
                }
            }
            if let Some(cur) = self.read_local_value(s.inst, lidx) {
                self.record_coercion(s.inst, value, val_ty, cur);
                let structural = match self.types.kind(cur) {
                    TyKind::Named(_) | TyKind::Generic { .. } => {
                        crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                            .structure(cur)
                    }
                    _ => Some(cur),
                };
                if !matches!(val_ty, Ty::VOID | Ty::NULL)
                    && structural.is_some_and(|ty| {
                        matches!(self.types.kind(ty), TyKind::Variant(_) | TyKind::Union(_))
                            && (crate::narrowing::always_present(value)
                                || self.types.strip_nullish(ty).1.is_none())
                    })
                {
                    use crate::narrowing::Assignment;
                    assignment = if self.index.expressions.literal_tag(value).is_some() {
                        Some(Assignment::LiteralTag)
                    } else {
                        self.types
                            .typeof_tag(self.ctx, val_ty)
                            .map(Assignment::TypeOf)
                    };
                }
            }
            self.mark_written(s.inst, lidx);
        }
        if let Some(fact) = assignment {
            self.record_site(s.inst, expr, SiteResolution::Assignment(fact));
        }
        s.guards
            .assigned(id, assignment, || self.index.expressions.literal_tag(value));
        Ok(val_ty)
    }

    pub(super) fn eval_local_get(&mut self, s: &mut EvalState<'h>, id: LocalId) -> Result<Ty> {
        let Some(lidx) = self.index.local_idx(id) else {
            return Ok(Ty::OPEN);
        };
        let local = self.index.locals.rows[lidx];
        if matches!(
            self.index.view(self.state.instances[s.inst].template).kind,
            TemplateKind::FieldInitializers(_)
        ) && let Some(Receiver::Class(class)) = self.state.instances[s.inst].receiver
            && let Some(ctor) = self.state.class_insts[class].ctor_inst
            && local.owner == self.state.instances[ctor].template
            && let Some(loc) = self.local_location(ctor, lidx)
        {
            return Ok(self.read_loc(loc, s.inst));
        }
        let Some(mut ty) = self.read_local_value(s.inst, lidx) else {
            return Ok(local.declared);
        };
        if local.flags.contains(LocalFlags::DEFERRED)
            && !self.state.inst_written[s.inst].contains(lidx.index())
            && ty == Ty::BOTTOM
        {
            return Ok(Ty::VOID);
        }
        if let Some(ex) = s.guards.excluded(id) {
            ty = self.types.exclude_absences(ty, ex);
        }
        if let TyKind::Union(span) = self.types.kind(ty) {
            use crate::narrowing::{Discriminant, Path};
            let path = Path::local(id);
            let facts = s.guards.tags(&path, Discriminant::TypeOf);
            if facts.clone().next().is_some() {
                let members: Vec<_> = self
                    .types
                    .ty_slice(span)
                    .iter()
                    .copied()
                    .filter(|&t| {
                        self.types.typeof_tag(self.ctx, t).is_none_or(|tag| {
                            facts.clone().all(|(guard, equal)| (guard == tag) == equal)
                        })
                    })
                    .collect();
                ty = self.types.union(&members);
            }
        }
        Ok(ty)
    }

    pub(crate) fn declared_collection(
        &mut self,
        inst: InstanceId,
        constructor: &crate::source::Constructor<'h>,
    ) -> Result<Ty> {
        let parameters = self.eval_type_args(inst, constructor.types);
        let base = shapes::TypeName::new(self.ctx, constructor.kind.name().into());
        let bound = self.types.generic(base, &parameters);
        self.instantiate_annotated_class(bound, 0, Some(inst))
    }

    pub(super) fn eval_collection_constructor(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        constructor: crate::source::Constructor<'h>,
    ) -> Result<Ty> {
        let is_map = constructor.kind == crate::source::CollectionKind::Map;
        let init = constructor.init;
        let input = init.map(|e| self.eval_expr(s, e)).transpose()?;
        if !constructor.types.is_empty() {
            return self.declared_collection(s.inst, &constructor);
        }
        let base = shapes::TypeName::new(self.ctx, constructor.kind.name().into());
        if input == Some(Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let source = input.map(|ty| {
            let present = self.types.strip_nullish(ty).0;
            self.resolve_cell_read(s.inst, present)
        });
        let mut parameters = [Ty::DYNAMIC; 2];
        if let Some(source) = source {
            if is_map {
                if let Some(Expr::Array(entries, _)) = init
                    && let Some(Expr::Array(pair, _)) = entries.first()
                    && let [key, value] = pair.as_slice()
                {
                    parameters = [self.eval_expr(s, key)?, self.eval_expr(s, value)?];
                } else if let Some(elem) = builtins::iterated_element(self.ctx, self.types, source)
                {
                    match self.types.kind(elem) {
                        TyKind::Array(value) => parameters.fill(value),
                        TyKind::Tuple(span) if let [key, value] = self.types.ty_slice(span) => {
                            parameters = [*key, *value]
                        }
                        _ => {}
                    }
                }
            } else if let Some(elem) = builtins::iterated_element(self.ctx, self.types, source) {
                parameters[0] = elem;
            }
        }
        if parameters.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let parameters = parameters.map(|t| if t == Ty::OPEN { Ty::DYNAMIC } else { t });
        let ty = self
            .types
            .generic(base, &parameters[..if is_map { 2 } else { 1 }]);
        self.record_site(s.inst, expr, SiteResolution::Inferred(ty));
        Ok(ty)
    }

    pub(super) fn check_timer_member(&self, receiver: Ty, offset: u32) -> Result<()> {
        if receiver == Ty::TIMER {
            let locations = &self.hir.locations;
            let member = locations
                .member_text(offset)
                .ok_or_else(|| Diagnostic::internal("Timeout member has no source expression"))?;
            return Err(Diagnostic::unsupported(format!(
                "Timeout member '{member}' is not supported"
            ))
            .with_fallback_span(locations.member_span(offset)));
        }
        Ok(())
    }

    pub(super) fn boxed_members(&self, ty: Ty) -> bool {
        match self.types.kind(ty) {
            TyKind::Dynamic | TyKind::Symbol | TyKind::ClassConstructor(_) => true,
            TyKind::ClassInst(id) => self.state.class_insts[id].prototype.is_some(),
            TyKind::Union(span) => {
                let members = self.types.ty_slice(span);
                members.iter().any(|&m| self.boxed_members(m))
                    || members.iter().any(|&m| self.type_may_be_array(m))
                        && members.iter().any(|&m| {
                            matches!(self.types.kind(m), TyKind::String | TyKind::Literal(_))
                        })
                    || members.iter().all(|&m| {
                        matches!(
                            builtins::receiver_of(self.ctx, self.decls, self.types, m),
                            Some(
                                crate::methods::Receiver::Value(crate::methods::Kind::Array)
                                    | crate::methods::Receiver::Collection(_)
                            )
                        )
                    })
            }
            _ => false,
        }
    }

    pub(super) fn dict_cell(&self, ty: Ty) -> bool {
        matches!(
            self.types.kind(ty),
            TyKind::Cell {
                kind: CellKind::Dict,
                ..
            }
        )
    }

    pub(super) fn empty_record(&self, ty: Ty) -> bool {
        self.types
            .closed_record(ty)
            .is_some_and(|props| self.types.object_slice(props).is_empty())
    }

    pub(super) fn eval_index(
        &mut self,
        s: &mut EvalState<'h>,
        site: &'h Expr,
        obj_ty: Ty,
        index: &'h Expr,
        byte_offset: u32,
    ) -> Result<Ty> {
        let (obj_def, _) = self.types.strip_nullish(obj_ty);
        self.check_timer_member(obj_def, byte_offset)?;
        let idx_ty = self.eval_expr(s, index)?;
        if let TyKind::Cell { loc, kind } = self.types.kind(obj_def) {
            if kind == CellKind::Dict && self.state.dict_reads.insert(loc.index()) {
                self.state.facts.mark(Fact::Storage(loc));
            }
            if idx_ty != Ty::BOTTOM && !kind.accepts_index(self.types.widened(idx_ty)) {
                self.write_loc(loc, Ty::OPEN);
            }
        }
        let obj_ty = self.resolve_cell_read(s.inst, obj_ty);
        if obj_ty == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        if let Expr::String(name) = index {
            let stripped = self.types.strip_nullish(obj_ty).0;
            let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
            if let Some(ty) = self.member_type(s.inst, site, stripped, name, class)? {
                return Ok(ty);
            }
        }
        let receiver = self.types.strip_nullish(obj_ty).0;
        if self.boxed_members(receiver)
            || receiver == Ty::OPEN && self.dict_cell(obj_def)
            || self.empty_record(receiver)
            || matches!(self.types.kind(obj_def), TyKind::ClassInst(_))
        {
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
        }
        let position = self.index.expressions.tuple_position(index);
        if matches!(self.types.kind(obj_def), TyKind::ClassInst(_)) {
            self.make_dynamic(obj_def);
            return Ok(Ty::DYNAMIC);
        }
        Ok(
            builtins::index_type(self.ctx, self.decls, self.types, obj_ty, position)
                .unwrap_or(Ty::OPEN),
        )
    }

    pub(super) fn eval_property_get(
        &mut self,
        s: &mut EvalState<'h>,
        site: &'h Expr,
        object: &'h Expr,
        property: &str,
        byte_offset: u32,
    ) -> Result<Ty> {
        if matches!(object, Expr::ClassRef(_))
            && self.index.expressions.static_field(object).is_some()
        {
            return Ok(self.read_static_field(s.inst, object));
        }
        let receiver = self.eval_expr(s, object)?;
        if self
            .index
            .view(self.state.instances[s.inst].template)
            .argument_count(site)
            .is_some()
        {
            return Ok(receiver);
        }
        let (ty, access) = self.property_read(s, object, property, byte_offset, receiver)?;
        if let Some(access) = access {
            self.record_site(s.inst, site, access);
        }
        Ok(ty)
    }

    pub(crate) fn property_read(
        &mut self,
        s: &EvalState<'h>,
        object: &'h Expr,
        property: &str,
        byte_offset: u32,
        mut obj_ty: Ty,
    ) -> Result<(Ty, Option<SiteResolution>)> {
        if matches!(object, Expr::ClassRef(_)) {
            self.make_dynamic(obj_ty);
            return Ok((Ty::DYNAMIC, Some(SiteResolution::DynamicMember(None))));
        }
        if obj_ty == Ty::BOTTOM {
            return Ok((Ty::BOTTOM, None));
        }
        let (stripped, _) = self.types.strip_nullish(obj_ty);
        self.check_timer_member(stripped, byte_offset)?;
        if matches!(property, "payload" | "val") && stripped == self.types.named(self.ctx, "Error")
        {
            return Err(Diagnostic::unsupported(format!(
                "property {property} is not supported on Error yet"
            ))
            .with_fallback_span(self.hir.locations.member_span(byte_offset)));
        }
        if let TyKind::Cell {
            loc,
            kind: CellKind::Dict,
        } = self.types.kind(stripped)
        {
            if self.state.dict_reads.insert(loc.index()) {
                self.state.facts.mark(Fact::Storage(loc));
            }
            obj_ty = self.resolve_cell_read(s.inst, obj_ty);
        }
        let stripped = self.types.strip_nullish(obj_ty).0;
        if property == "val"
            && let Some(path) = crate::narrowing::path(object)
            && let Some(payload) = self.guarded_payload(s, &path, stripped)
        {
            return Ok((payload, None));
        }
        let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
        let (ty, mut access) = self.member_read(s.inst, stripped, property, class, byte_offset)?;
        if let Some(ty) = ty {
            return Ok((ty, access));
        }
        if self.types.closed_record(stripped).is_some() {
            if self.hir.locations.is_pattern_key(byte_offset) {
                return Ok((Ty::VOID, access));
            }
            if matches!(object, Expr::LocalGet(id) if self.index.local_idx(*id).is_some_and(|i| self.index.locals.rows[i].flags.contains(LocalFlags::PARAM)))
            {
                access = Some(SiteResolution::DynamicMember(None));
            }
            return Ok((Ty::DYNAMIC, access));
        }
        Ok((Ty::OPEN, access))
    }

    fn guarded_payload(
        &mut self,
        s: &EvalState<'h>,
        path: &crate::narrowing::Path<'h>,
        receiver: Ty,
    ) -> Option<Ty> {
        let guards = s.guards.tags(path, crate::narrowing::Discriminant::Tag);
        guards.clone().next()?;
        let shape = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
            .structure(receiver)?;
        let TyKind::Union(span) = self.types.kind(shape) else {
            return None;
        };
        let mut payload = Ty::BOTTOM;
        for member in self.types.ty_slice(span).to_vec() {
            let tag = builtins::property_type(self.ctx, self.decls, self.types, member, "tag")?;
            let TyKind::Literal(tag) = self.types.kind(tag) else {
                return None;
            };
            if guards
                .clone()
                .all(|(case, equal)| (case == tag.get(self.ctx)) == equal)
            {
                let ty = builtins::property_type(self.ctx, self.decls, self.types, member, "val")
                    .unwrap_or(Ty::VOID);
                payload = self.types.join(payload, ty);
            }
        }
        (payload != Ty::BOTTOM).then_some(payload)
    }

    pub(super) fn member_type(
        &mut self,
        inst: InstanceId,
        site: &'h Expr,
        stripped: Ty,
        property: &str,
        class: Option<ClassInstId>,
    ) -> Result<Option<Ty>> {
        let (ty, access) = self.member_read(
            inst,
            stripped,
            property,
            class,
            site.byte_offset().unwrap_or_default(),
        )?;
        if let Some(access) = access {
            self.record_site(inst, site, access);
        }
        Ok(ty)
    }

    pub(super) fn member_read(
        &mut self,
        inst: InstanceId,
        stripped: Ty,
        property: &str,
        class: Option<ClassInstId>,
        byte_offset: u32,
    ) -> Result<(Option<Ty>, Option<SiteResolution>)> {
        let mut access = None;
        if stripped == Ty::OPEN || self.boxed_members(stripped) {
            access = Some(SiteResolution::DynamicMember(None));
        }
        let bytes_union = matches!(self.types.kind(stripped), TyKind::Union(span) if self.types.ty_slice(span).iter().any(|&member| matches!(self.types.kind(member), TyKind::Named(name) if name.get(self.ctx) == "Uint8Array")));
        if stripped == Ty::DYNAMIC || bytes_union {
            for template in self.index.builtins() {
                let view = self.index.view(template);
                let getter = matches!(
                    view.kind,
                    TemplateKind::Builtin(b) if matches!(b.key, crate::engine::boundary::BuiltinKey::Getter(_))
                );
                if view.name == property && (stripped == Ty::DYNAMIC || getter) {
                    self.boxed_arm(template.uncaptured(), inst)?;
                    if getter && bytes_union {
                        let dispatch = self.boxed_dispatcher(byte_offset);
                        access = Some(SiteResolution::DynamicMember(Some(dispatch)));
                    }
                }
            }
        }
        if stripped == Ty::DYNAMIC || self.types.has_func(stripped) {
            access = Some(SiteResolution::DynamicMember(None));
            self.make_dynamic(stripped);
            return Ok((Some(Ty::DYNAMIC), access));
        }
        if let Some(class) = class {
            if let Some(loc) = self.class_field_loc(class, property) {
                return Ok((Some(self.read_loc(loc, inst)), access));
            }
            if let Some(target) = self.request_accessor(inst, class, property, None)? {
                access = Some(SiteResolution::ReadMember(target));
                return Ok((
                    Some(self.read_loc(self.state.instances[target].return_loc, inst)),
                    access,
                ));
            }
            access = Some(SiteResolution::DynamicMember(None));
            return Ok((Some(Ty::DYNAMIC), access));
        }
        Ok((
            builtins::property_type(self.ctx, self.decls, self.types, stripped, property),
            access,
        ))
    }

    pub(super) fn class_declaration(&self, id: ClassInstId) -> &'h perry_hir::ir::Class {
        self.index
            .class(self.state.class_insts[id].class)
            .declaration
    }

    pub(super) fn disposal_template(&self, class: ClassInstId) -> Option<TemplateId> {
        let method = self
            .class_declaration(class)
            .computed_members
            .iter()
            .rev()
            .find(|m| hir_compat::dispose_method(m))?;
        self.index.template_of_func(method.function.id)
    }

    pub(super) fn class_field_loc(&self, cinst_id: ClassInstId, property: &str) -> Option<LocId> {
        let cinst = &self.state.class_insts[cinst_id];
        let f_idx = self
            .index
            .class(cinst.class)
            .fields
            .iter()
            .position(|(f, _)| f.name == property)?;
        self.state.field_locs[cinst.field_locs].get(f_idx).copied()
    }

    pub(super) fn object_props_of(&mut self, stripped: Ty) -> Option<Vec<ObjectProp>> {
        if let TyKind::Object { props, .. } = self.types.kind(stripped) {
            return Some(self.types.object_slice(props).to_vec());
        }
        let shape = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
            .structure(stripped)?;
        let props = self.types.closed_record(shape)?;
        let mut props = self.types.object_slice(props).to_vec();
        for p in &mut props {
            if p.optional {
                p.ty = self.types.with_absences(p.ty, Absence::Undefined);
            }
        }
        Some(props)
    }

    pub(super) fn eval_object_spread(
        &mut self,
        s: &mut EvalState<'h>,
        parts: &'h [perry_hir::ir::ObjectPart],
    ) -> Result<Ty> {
        if let Some(fields) = hir_compat::literal_properties(parts) {
            return self.eval_object_fields(s, fields.into_iter());
        }
        if parts
            .iter()
            .any(|part| part.defines_key() && hir_compat::static_property(part).is_none())
        {
            for operand in parts.iter().flatten() {
                self.eval_coerced(s, operand, Ty::DYNAMIC)?;
            }
            return Ok(Ty::DYNAMIC);
        }
        let mut props: Vec<ObjectProp> = Vec::new();
        let (mut is_dynamic, mut has_bottom) = (false, false);
        for part in parts {
            let val_expr = part.value();
            let val_ty = self.eval_expr(s, val_expr)?;
            if val_ty == Ty::BOTTOM {
                has_bottom = true;
                continue;
            }
            if let Some(key) = hir_compat::static_property(part) {
                self.record_coercion(s.inst, val_expr, val_ty, Ty::DYNAMIC);
                let val_ty = self.escaping_type(s.inst, val_ty);
                let norm = self
                    .types
                    .normalize_for_storage(self.ctx, self.decls, val_ty);
                let field = self.types.property(key, norm, false);
                if let Some(ex) = props.iter_mut().find(|p| p.name == field.name) {
                    ex.ty = match val_expr {
                        Expr::Null => self.types.with_absences(ex.ty, Absence::Null),
                        Expr::Undefined => self.types.with_absences(ex.ty, Absence::Undefined),
                        _ => norm,
                    };
                } else {
                    props.push(field);
                }
            } else {
                let (stripped, _) = self.types.strip_nullish(val_ty);
                if stripped == Ty::DYNAMIC {
                    is_dynamic = true;
                    continue;
                }
                for sp in self.object_props_of(stripped).into_iter().flatten() {
                    if let Some(ex) = props.iter_mut().find(|p| p.name == sp.name) {
                        *ex = sp;
                    } else {
                        props.push(sp);
                    }
                }
            }
        }
        if has_bottom {
            Ok(Ty::BOTTOM)
        } else if is_dynamic {
            Ok(Ty::DYNAMIC)
        } else {
            Ok(self.types.object(&props, None))
        }
    }
}
