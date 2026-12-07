//! Property access, class fields, object spreads, collections, and function comparisons.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_children(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        evaluated: Option<&Expr>,
    ) -> Result<bool> {
        let mut result = Ok(false);
        perry_hir::walker::walk_expr_children(expr, &mut |child| {
            if let Ok(may_hook) = &mut result
                && !evaluated.is_some_and(|e| std::ptr::eq(e, child))
            {
                match self.eval_expr(s, child) {
                    Ok(ty) => *may_hook |= self.may_invoke_to_primitive(ty),
                    Err(err) => result = Err(err),
                }
            }
        });
        result
    }

    /// `String(object)` or a template part: a class instance's `toString` is resolved here,
    /// and ToString of any other object reads its methods as a dynamic value's properties.
    pub(super) fn eval_string_coerce(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        object: &'h Expr,
    ) -> Result<Ty> {
        let ty = self.eval_expr(s, object)?;
        let receiver = self.types.strip_nullish(ty).0;
        let Some(class) = self.resolve_class_inst(s.inst, receiver, 0)? else {
            // ToString reads an object's `toString` and `valueOf` as a dynamic value's
            // properties, so its function fields are boxed for generated code to call.
            self.record_coercion(s.inst, object, ty, Ty::DYNAMIC);
            if self.may_invoke_to_primitive(ty) {
                self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
            }
            return Ok(Ty::STRING);
        };
        if let Some(template) = self.index.prototype_member(
            self.class_insts[class].class,
            "toString",
            MemberKind::Method,
        ) {
            let target = self.request_instance(
                InstanceReq::new(template, &[], Some(s.inst))
                    .receiver(Some(Receiver::Class(class))),
            )?;
            self.record_site(s.inst, expr, SiteResolution::ReadMember(target));
        }
        Ok(Ty::STRING)
    }

    pub(super) fn eval_member_assignment(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        object: &'h Expr,
        key: hir_compat::MemberKey<'h>,
        value: &'h Expr,
    ) -> Result<Ty> {
        self.clear_site(s.inst, expr);
        let receiver = self.eval_expr(s, object)?;
        let receiver = self.types.strip_nullish(receiver).0;
        let key_type = match key {
            hir_compat::MemberKey::Named(..) => Ty::STRING,
            hir_compat::MemberKey::Computed(index, _) => {
                if self.type_may_be_array(receiver) {
                    self.mark_sparse_writes();
                }
                self.eval_expr(s, index)?
            }
        };
        let ty = self.eval_expr(s, value)?;
        self.write_member(s.inst, receiver, key_type, ty)?;
        // A class value is its constructor object, which holds the static members.
        let constructor = self
            .types
            .alternatives(&receiver)
            .iter()
            .any(|&a| matches!(self.types.kind(a), TyKind::ClassConstructor(_)));
        if receiver == Ty::DYNAMIC || self.types.has_func(receiver) || constructor {
            match key {
                hir_compat::MemberKey::Named(name, _) => {
                    self.note_function_meta_name(name);
                    if matches!(name, "call" | "apply") {
                        self.mark_mutates_call_or_apply();
                    }
                }
                hir_compat::MemberKey::Computed(..) => {
                    self.note_function_meta_key(key_type);
                    self.note_call_or_apply_write_key(key_type);
                }
            }
        }
        if receiver == Ty::DYNAMIC && !self.reads_enumerable_keys(s.inst) {
            self.mark_mutates_dynamic();
        }
        if key.name().is_none() && self.may_invoke_to_primitive(key_type) {
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
        }
        if constructor {
            self.make_dynamic(receiver);
        }
        if receiver == Ty::DYNAMIC
            || constructor
            || self.dict_cell(receiver) && self.resolve_cell_read(s.inst, receiver) == Ty::OPEN
            || self.empty_record(receiver)
            || key.name().is_none() && matches!(self.types.kind(receiver), TyKind::ClassInst(_))
            || key
                .name()
                .is_some_and(|name| self.own_error_property(receiver, name))
        {
            self.record_site(s.inst, expr, SiteResolution::DynamicMember(None));
            self.record_coercion(s.inst, value, ty, Ty::DYNAMIC);
            return Ok(ty);
        }
        if let Some(name) = key.name() {
            self.assign_property(s, expr, receiver, name, value, ty)?;
        }
        self.coerce_array_write(s.inst, receiver, std::slice::from_ref(value), &[ty]);
        Ok(ty)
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
        let existing = self.facts[loc];
        let mut storage = self.types.normalize_for_storage(self.ctx, self.decls, ty);
        if matches!(value, Expr::Array(items, _) if items.is_empty())
            && let TyKind::Cell { loc: element, .. } = self.types.kind(ty)
        {
            match self.types.kind(existing) {
                TyKind::Cell { loc: prior, kind } if kind.is_array() => {
                    self.facts.share_elements(self.types, prior, element);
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
            .class(self.class_insts[class].class)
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
                .prototype_member(self.class_insts[receiver].class, property, kind)
        else {
            return Ok(None);
        };
        self.request_instance(
            InstanceReq::new(template, assigned.as_slice(), Some(caller))
                .receiver(Some(Receiver::Class(receiver))),
        )
        .map(Some)
    }

    pub(super) fn eval_local_get(&mut self, s: &mut EvalState<'h>, id: LocalId) -> Result<Ty> {
        let Some(lidx) = self.index.local_idx(id) else {
            return Ok(Ty::OPEN);
        };
        let local = self.index.locals.rows[lidx];
        if matches!(
            self.index.view(self.instances[s.inst].template).kind,
            TemplateKind::FieldInitializers(_)
        ) && let Some(Receiver::Class(class)) = s.receiver
            && let Some(ctor) = self.class_insts[class].ctor_inst
            && local.owner == self.instances[ctor].template
            && let Some(loc) = self.local_location(ctor, lidx)
        {
            return Ok(self.read_loc(loc, s.inst));
        }
        let Some(mut ty) = self.read_local_value(s.inst, lidx) else {
            return Ok(local.declared);
        };
        if local.flags.contains(LocalFlags::DEFERRED)
            && !self.inst_written[s.inst].contains(lidx.index())
            && ty == Ty::BOTTOM
        {
            return Ok(Ty::VOID);
        }
        if !local.flags.contains(LocalFlags::WRITTEN_FROM_CLOSURE)
            && let Some(ex) = s.guards.excluded(&crate::narrowing::Path::local(id))
        {
            ty = self.types.exclude_absences(ty, ex);
        }
        Ok(ty)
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
        if let Some(SiteResolution::CollectionNew(declared)) = self.index.expressions.declared(expr)
        {
            let bound = self
                .index
                .substitute(self.types, declared, &self.type_bindings[s.inst]);
            let ty = self.instantiate_annotated_class(bound, 0, Some(s.inst))?;
            self.record_site(s.inst, expr, SiteResolution::CollectionNew(ty));
            return Ok(ty);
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
                } else if let Some(elem) = self.iterated_element_of(s.inst, source) {
                    match self.types.kind(elem) {
                        TyKind::Array(value) => parameters.fill(value),
                        TyKind::Tuple(span) if let [key, value] = self.types.ty_slice(span) => {
                            parameters = [*key, *value]
                        }
                        _ => {}
                    }
                }
            } else if let Some(elem) = self.iterated_element_of(s.inst, source) {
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
        self.record_site(s.inst, expr, SiteResolution::CollectionNew(ty));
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
            TyKind::ClassInst(id) => self.class_insts[id].prototype.is_some(),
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

    /// A closed record whose fields differ in type and include a non-scalar, which a computed
    /// key reads as a dynamic value. Differing scalar fields read as the union of their types.
    fn dynamic_record_read(&mut self, ty: Ty) -> bool {
        let Some(props) = self.types.closed_record(ty) else {
            return false;
        };
        let fields: Vec<Ty> = self
            .types
            .object_slice(props)
            .iter()
            .map(|p| p.ty)
            .collect();
        let present: Vec<Ty> = fields
            .into_iter()
            .map(|field| {
                let (inner, _) = self.types.strip_nullish(field);
                self.types.widened(inner)
            })
            .collect();
        let scalar = |ty: Ty| {
            matches!(
                self.types.kind(ty),
                TyKind::Number
                    | TyKind::Int32
                    | TyKind::Integer(_)
                    | TyKind::String
                    | TyKind::Boolean
                    | TyKind::BigInt
            )
        };
        present.iter().any(|&ty| !scalar(ty))
            && present
                .first()
                .is_some_and(|&first| present.iter().any(|&ty| ty != first))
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
        if self.may_invoke_to_primitive(idx_ty) {
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
        }
        if let TyKind::Cell { loc, kind } = self.types.kind(obj_def) {
            if kind == CellKind::Dict && self.dict_reads.insert(loc.index()) {
                self.facts.mark(Fact::Storage(loc));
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
        if idx_ty == Ty::SYMBOL
            || matches!(index, Expr::WellKnownSymbol(_))
            || (receiver == self.types.named(self.ctx, "Uint8Array") && !self.is_index(idx_ty))
        {
            self.reach_homes(receiver);
            self.read_key(s.inst, index, idx_ty);
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        let is_class = self.types.alternatives(&obj_def).iter().any(|&a| {
            matches!(
                self.types.kind(a),
                TyKind::ClassInst(_) | TyKind::ClassConstructor(_)
            )
        });
        if receiver == Ty::DYNAMIC || self.boxed_members(receiver) || is_class {
            if self.is_index(idx_ty) {
                self.record_numeric_class_reads(s.inst);
            } else {
                self.reach_homes(receiver);
                self.read_key(s.inst, index, idx_ty);
                if !matches!(
                    self.types.kind(idx_ty),
                    TyKind::String | TyKind::Literal(_) | TyKind::Symbol
                ) {
                    self.record_coercion(s.inst, index, idx_ty, Ty::DYNAMIC);
                }
            }
        }
        if self.boxed_members(receiver)
            || receiver == Ty::OPEN && self.dict_cell(obj_def)
            || self.empty_record(receiver)
            || is_class
        {
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
        }
        let position = self.index.expressions.tuple_position(index);
        if position.is_none() || !matches!(self.types.kind(receiver), TyKind::Tuple(_)) {
            s.absent_element = Some(site);
        }
        if position.is_none() && self.dynamic_record_read(receiver) {
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if is_class {
            self.make_dynamic(obj_def);
            return Ok(Ty::DYNAMIC);
        }
        let result = builtins::index_type(self.ctx, self.decls, self.types, obj_ty, position)
            .unwrap_or(Ty::OPEN);
        if self.type_may_be_array(receiver) && self.types.has_func(result) {
            return Ok(self.types.union(&[result, Ty::VOID]));
        }
        Ok(result)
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
        if property == "prototype" && !self.reads_enumerable_keys(s.inst) {
            self.mark_exposes_builtin_proto();
        }
        if matches!(object, Expr::ClassRef(_)) {
            self.note_function_meta_name(property);
            let constructor = self.eval_expr(s, object)?;
            self.make_dynamic(constructor);
            self.read_builtins(s.inst, |key| key.named(property));
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if property == "length"
            && let Expr::LocalGet(id) = object
            && Some(*id) == self.index.view(self.instances[s.inst].template).argc
        {
            self.record_site(s.inst, site, SiteResolution::Local(*id));
            return self.eval_expr(s, object);
        }
        let mut obj_ty = self.eval_expr(s, object)?;
        if obj_ty == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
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
            if self.dict_reads.insert(loc.index()) {
                self.facts.mark(Fact::Storage(loc));
            }
            obj_ty = self.resolve_cell_read(s.inst, obj_ty);
        }
        let stripped = self.types.strip_nullish(obj_ty).0;
        if property == "val"
            && let Some(path) = crate::narrowing::path(object)
            && let Some(payload) = self.guarded_payload(s, &path, stripped)
        {
            return Ok(payload);
        }
        let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
        if let Some(ty) = self.member_type(s.inst, site, stripped, property, class)? {
            return Ok(ty);
        }
        let receiver_homes = self.direct_homes(self.types.kind(stripped));
        if receiver_homes != Homes::default()
            && self.index.builtins().any(|template| {
                matches!(self.index.view(template).kind, TemplateKind::Builtin(b)
                    if b.homes().intersects(receiver_homes) && b.matches(&|key| key.named(property)))
            })
        {
            self.facts.homes.insert(receiver_homes);
            self.read_builtins(s.inst, |key| key.named(property));
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if self.own_error_property(stripped, property) {
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if self.types.closed_record(stripped).is_some() {
            if self.hir.locations.is_pattern_key(byte_offset) {
                return Ok(Ty::VOID);
            }
            if matches!(object, Expr::LocalGet(id) if self.index.local_idx(*id).is_some_and(|i| self.index.locals.rows[i].flags.contains(LocalFlags::PARAM)))
            {
                self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            }
            return Ok(Ty::DYNAMIC);
        }
        Ok(Ty::OPEN)
    }

    /// Whether `property` of `receiver` is an own property of an `Error` object such as
    /// Node's `code`, kept in the property storage all dynamic views of the error share.
    pub(super) fn own_error_property(&mut self, receiver: Ty, property: &str) -> bool {
        receiver == self.types.named(self.ctx, "Error")
            && !matches!(property, "payload" | "val")
            && builtins::property_type(self.ctx, self.decls, self.types, receiver, property)
                .is_none()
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
        let reflective_class = class.is_some_and(|id| {
            self.class_insts[id].prototype.is_some()
                || self
                    .index
                    .class(self.class_insts[id].class)
                    .identity_template()
                    .is_some_and(|tid| self.is_dynamic(tid, inst))
        });
        if stripped == Ty::OPEN || self.boxed_members(stripped) || reflective_class {
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
        }
        let bytes_union = matches!(self.types.kind(stripped), TyKind::Union(span) if self.types.ty_slice(span).iter().any(|&member| matches!(self.types.kind(member), TyKind::Named(name) if name.get(self.ctx) == "Uint8Array")));
        let constructor = self
            .types
            .alternatives(&stripped)
            .iter()
            .any(|&a| matches!(self.types.kind(a), TyKind::ClassConstructor(_)));
        if stripped == Ty::DYNAMIC || constructor {
            self.read_builtins(inst, |key| key.named(property));
        } else if bytes_union
            && self.index.builtins().any(|template| {
                matches!(self.index.view(template).kind, TemplateKind::Builtin(b) if matches!(b.key, BuiltinKey::Getter(name) if name == property))
            })
        {
            // A byte view in a union reads its getters through the dispatcher.
            self.facts.homes.insert(Homes::of(&[Home::TypedArrayPrototype]));
            self.read_builtins(inst, |key| key.named(property));
            let dispatch = self.boxed_dispatcher(site.byte_offset().unwrap_or_default());
            self.record_site(inst, site, SiteResolution::DynamicMember(Some(dispatch)));
        }
        // A class value is its constructor object, which holds the static members.
        if stripped == Ty::DYNAMIC || self.types.has_func(stripped) || constructor {
            self.note_function_meta_name(property);
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
            self.make_dynamic(stripped);
            return Ok(Some(Ty::DYNAMIC));
        }
        if let Some(class) = class {
            if let Some(loc) = self.class_field_loc(class, property) {
                let ty = self.read_loc(loc, inst);
                if reflective_class {
                    self.make_dynamic(ty);
                    return Ok(Some(Ty::DYNAMIC));
                }
                return Ok(Some(ty));
            }
            if let Some(target) = self.request_accessor(inst, class, property, None)? {
                self.record_site(inst, site, SiteResolution::ReadMember(target));
                return Ok(Some(self.read_loc(self.instances[target].return_loc, inst)));
            }
            let cid = self.class_insts[class].class;
            if property == "constructor" {
                self.facts.escape_constructor(self.index, cid);
            } else if std::iter::once(cid)
                .chain(self.index.ancestry(cid))
                .any(|c| {
                    self.index
                        .class(c)
                        .members
                        .iter()
                        .any(|&(name, kind, _)| kind == MemberKind::Method && name == property)
                })
            {
                self.make_dynamic(stripped);
                self.read_builtins(inst, |key| key.named(property));
            }
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
            return Ok(Some(Ty::DYNAMIC));
        }
        Ok(builtins::property_type(
            self.ctx, self.decls, self.types, stripped, property,
        ))
    }

    pub(super) fn class_declaration(&self, id: ClassInstId) -> &'h perry_hir::ir::Class {
        self.index.class(self.class_insts[id].class).declaration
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

    /// `receiver[key] = value`. A key that is not an index can name a conversion method.
    /// Writing a symbol key (such as `Symbol.iterator = null`) can also disable iteration even
    /// without a boxed guest function.
    pub(super) fn write_member(
        &mut self,
        reader: InstanceId,
        receiver: Ty,
        key: Ty,
        value: Ty,
    ) -> Result<()> {
        self.write_cell_indexed(receiver, key, value);
        if self.is_index(key) {
            return Ok(());
        }
        if !self.reads_enumerable_keys(reader)
            && self.target_may_affect_iterators(reader, receiver)
            && self.types.alternatives(&key).iter().any(|&a| {
                matches!(
                    self.types.kind(a),
                    TyKind::Symbol | TyKind::Dynamic | TyKind::Open
                )
            })
        {
            self.mark_mutates_iterator()?;
        }
        self.place(value)
    }

    pub(super) fn eval_object_values(
        &mut self,
        s: &mut EvalState<'h>,
        object: &'h Expr,
        entries: bool,
    ) -> Result<Ty> {
        let obj_ty = self.eval_expr(s, object)?;
        if obj_ty == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        let obj_ty = self.resolve_cell_read(s.inst, obj_ty);
        let stripped = self.types.strip_nullish(obj_ty).0;
        let pair = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
            .dictionary(stripped)
            .or_else(|| {
                (stripped == self.types.named(self.ctx, "DataView"))
                    .then_some((Ty::STRING, Ty::DYNAMIC))
            });
        Ok(pair.map_or(Ty::OPEN, |(k, v)| {
            let elem = if entries {
                self.types.tuple(&[k, v])
            } else {
                v
            };
            self.types.array(elem)
        }))
    }

    /// `Object.fromEntries(entries)`: a `Record<string, V>` for an array of `[key, V]` pairs.
    /// Its keys are arbitrary, so it stores a dynamic value as a property does.
    pub(super) fn eval_from_entries(
        &mut self,
        s: &mut EvalState<'h>,
        entries: &'h Expr,
    ) -> Result<Ty> {
        self.place(Ty::DYNAMIC)?;
        let ent_ty = self.eval_expr(s, entries)?;
        if ent_ty == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        let stripped = self.types.strip_nullish(ent_ty).0;
        if let TyKind::Array(inner) = self.types.kind(stripped)
            && let TyKind::Tuple(span) = self.types.kind(inner)
            && let [_, val] = self.types.ty_slice(span)
        {
            let val = *val;
            return Ok(self.types.generic(
                shapes::TypeName::new(self.ctx, "Record".into()),
                &[Ty::STRING, val],
            ));
        }
        Ok(Ty::OPEN)
    }

    /// `key in object` and `Object.hasOwn(object, key)` observe whether a built-in function is
    /// installed on what `object` reaches, so they read the name as a property read does.
    pub(super) fn eval_presence(
        &mut self,
        s: &mut EvalState<'h>,
        object: &'h Expr,
        key: &'h Expr,
    ) -> Result<Ty> {
        let object = self.eval_expr(s, object)?;
        self.reach_homes(object);
        let key_ty = self.eval_expr(s, key)?;
        if self.may_invoke_to_primitive(key_ty) {
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
        }
        self.read_key(s.inst, key, key_ty);
        Ok(Ty::BOOLEAN)
    }

    pub(super) fn eval_delete(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        target: &'h Expr,
    ) -> Result<Ty> {
        if let Some((object, key)) = hir_compat::member(target) {
            let obj_ty = self.eval_expr(s, object)?;
            if let hir_compat::MemberKey::Computed(index, _) = key {
                let idx_ty = self.eval_expr(s, index)?;
                if self.may_invoke_to_primitive(idx_ty) {
                    self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
                }
                let sym_iter = match index {
                    Expr::WellKnownSymbol(name) => *name == "iterator",
                    _ => self.types.alternatives(&idx_ty).iter().any(|&a| {
                        matches!(
                            self.types.kind(a),
                            TyKind::Symbol | TyKind::Dynamic | TyKind::Open
                        )
                    }),
                };
                if !self.reads_enumerable_keys(s.inst)
                    && self.target_may_affect_iterators(s.inst, obj_ty)
                    && sym_iter
                {
                    self.mark_mutates_iterator()?;
                }
            }
            if self.types.alternatives(&obj_ty).iter().any(|&a| {
                matches!(
                    self.types.kind(a),
                    TyKind::ClassConstructor(_) | TyKind::ClassInst(_)
                )
            }) {
                self.make_dynamic(obj_ty);
            }
            if obj_ty == Ty::DYNAMIC && !self.reads_enumerable_keys(s.inst) {
                self.mark_mutates_dynamic();
            }
            if self.type_may_be_array(obj_ty) {
                self.mark_sparse_writes();
            }
        } else {
            self.eval_children(s, expr, None)?;
        }
        Ok(Ty::BOOLEAN)
    }

    /// The operands of the intrinsic `op` that `expr` lowers to, in order, and what it observes.
    pub(super) fn eval_intrinsic(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        op: perry_mir::Intrinsic,
        inputs: impl Iterator<Item = builtins::IntrinsicInput<'h>>,
    ) -> Result<()> {
        if op == perry_mir::Intrinsic::JsonDefineProperty {
            let target = self.boxed_dispatcher(expr.byte_offset().unwrap_or_default());
            self.record_site(s.inst, expr, SiteResolution::DynamicMember(Some(target)));
        }
        use builtins::IntrinsicInput::*;
        let mut operands = Vec::new();
        for input in inputs {
            match input {
                Dynamic(Some(operand)) => {
                    operands.push((operand, self.eval_coerced(s, operand, Ty::DYNAMIC)?));
                }
                Number(e) | Length(Some(e)) | CoerceNumber(e) | Display(e) | Required(e, ..) => {
                    let ty = self.eval_expr(s, e)?;
                    if matches!(
                        input,
                        Number(_) | Length(Some(_)) | CoerceNumber(_) | Display(_)
                    ) && self.may_invoke_to_primitive(ty)
                    {
                        self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
                    }
                }
                Literal(_) | Dynamic(None) | Length(None) => {}
            }
        }
        self.observe_reflectively(s.inst, op, Some(&operands))
    }

    pub(super) fn eval_property_update(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        object: &'h Expr,
        property: &str,
        byte_offset: u32,
    ) -> Result<Ty> {
        let ty = self.eval_expr(s, object)?;
        let receiver = self.types.strip_nullish(ty).0;
        if receiver == Ty::DYNAMIC {
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
            if !self.reads_enumerable_keys(s.inst) {
                self.mark_mutates_dynamic();
            }
        }
        let is_class_ctor = self
            .types
            .alternatives(&receiver)
            .iter()
            .any(|&a| matches!(self.types.kind(a), TyKind::ClassConstructor(_)));
        if is_class_ctor
            && (!matches!(object, Expr::ClassRef(_))
                || self.index.expressions.static_field(object).is_none())
        {
            self.make_dynamic(receiver);
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
        }
        if let Some(class) = self.resolve_class_inst(s.inst, receiver, byte_offset)? {
            if let Some(loc) = self.class_field_loc(class, property) {
                let field_ty = self.read_loc(loc, s.inst);
                if self.may_invoke_to_primitive(field_ty) {
                    self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
                }
            } else {
                let get = self.request_accessor(s.inst, class, property, None)?;
                let set = self.request_accessor(s.inst, class, property, Some(Ty::NUMBER))?;
                if let Some(getter) = get {
                    let get_ty = self.read_loc(self.instances[getter].return_loc, s.inst);
                    if self.may_invoke_to_primitive(get_ty) {
                        self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
                    }
                }
                if get.is_some() || set.is_some() {
                    self.record_site(s.inst, expr, SiteResolution::UpdateMember { get, set });
                }
            }
        } else if receiver != Ty::DYNAMIC
            && self.object_props_of(receiver).is_none_or(|props| {
                props
                    .iter()
                    .find(|p| self.types.name_str(p.name) == property)
                    .is_none_or(|p| self.may_invoke_to_primitive(p.ty))
            })
        {
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
        }
        Ok(Ty::NUMBER)
    }
    pub(super) fn class_field_loc(&self, cinst_id: ClassInstId, property: &str) -> Option<LocId> {
        let cinst = &self.class_insts[cinst_id];
        let f_idx = self
            .index
            .class(cinst.class)
            .fields
            .iter()
            .position(|(f, _)| f.name == property)?;
        self.field_locs[cinst.field_locs].get(f_idx).copied()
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
            self.demand_guest_runtime(s.inst, Runtime::ToPrimitive)?;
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
