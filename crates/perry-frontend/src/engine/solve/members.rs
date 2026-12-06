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
        if idx_ty == Ty::SYMBOL || matches!(index, Expr::WellKnownSymbol(_)) {
            self.reach_homes(receiver);
            self.read_key(s.inst, index, idx_ty);
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if receiver == Ty::DYNAMIC {
            self.read_key(s.inst, index, idx_ty);
        }
        if self.boxed_members(receiver)
            || receiver == Ty::OPEN && self.dict_cell(obj_def)
            || self.empty_record(receiver)
            || matches!(self.types.kind(obj_def), TyKind::ClassInst(_))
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
        if matches!(object, Expr::ClassRef(_)) {
            let constructor = self.eval_expr(s, object)?;
            self.make_dynamic(constructor);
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
        let receiver_homes = match self.types.kind(stripped) {
            TyKind::Named(name) => Homes::instance(name.get(self.ctx)),
            TyKind::Array(_) | TyKind::Tuple(_) => Homes::of(&[Home::ArrayPrototype]),
            TyKind::String | TyKind::Literal(_) => Homes::of(&[Home::StringPrototype]),
            _ => Homes::default(),
        };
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
        if stripped == Ty::OPEN || self.boxed_members(stripped) {
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
        }
        let bytes_union = matches!(self.types.kind(stripped), TyKind::Union(span) if self.types.ty_slice(span).iter().any(|&member| matches!(self.types.kind(member), TyKind::Named(name) if name.get(self.ctx) == "Uint8Array")));
        let constructor = matches!(self.types.kind(stripped), TyKind::ClassConstructor(_));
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
            if property == "name" {
                self.facts.reads_function_name = true;
            } else if property == "length" {
                self.facts.reads_function_length = true;
            }
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
            self.make_dynamic(stripped);
            return Ok(Some(Ty::DYNAMIC));
        }
        if let Some(class) = class {
            if let Some(loc) = self.class_field_loc(class, property) {
                return Ok(Some(self.read_loc(loc, inst)));
            }
            if let Some(target) = self.request_accessor(inst, class, property, None)? {
                self.record_site(inst, site, SiteResolution::ReadMember(target));
                return Ok(Some(self.read_loc(self.instances[target].return_loc, inst)));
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

    /// Records that `reader` reads, from a dynamic value, each built-in function that `read`
    /// selects: the one a property name names, or those a computed key can name.
    /// Records that `reader` reads the built-in functions and static methods whose keys `read`
    /// selects. [Self::activate_builtins] boxes those whose holder dynamic values reach.
    pub(super) fn read_builtins(&mut self, reader: InstanceId, read: impl Fn(BuiltinKey) -> bool) {
        for (template, first) in self.index.builtins().zip(&mut self.builtin_readers) {
            if let TemplateKind::Builtin(builtin) = self.index.view(template).kind
                && first.is_none()
                && builtin.matches(&read)
            {
                *first = Some(reader);
            }
        }
        for class in self.index.classes.values() {
            for &(name, template) in &class.statics {
                let first = &mut self.static_readers[template];
                if first.is_none() && read(BuiltinKey::Name(name)) {
                    *first = Some(reader);
                }
            }
        }
    }

    /// Records that `reader` reads the built-in functions the computed key `index` of type `key`
    /// can name: the row of a well-known symbol, none for an index, the names of a string literal
    /// or a union of them, every symbol row for another symbol, and any for another key.
    ///
    /// Another key read in `runtime.ts` names none: the module reads such keys only from
    /// enumerable own properties and replacer lists. A built-in is installed non-enumerable and
    /// becomes enumerable only through a definition, which reads the key it names
    /// ([Self::observe_reflectively]), and `JSON.stringify` reads the names of its replacer list
    /// where it is called.
    pub(super) fn read_key(&mut self, reader: InstanceId, index: &Expr, key: Ty) {
        if let Expr::WellKnownSymbol(symbol) = index {
            return self.read_builtins(reader, |key| key == BuiltinKey::Symbol(symbol));
        }
        if self.is_index(key) {
            return;
        }
        let names: Option<Vec<String>> = (self.types.alternatives(&key).iter())
            .map(|&alternative| match self.types.kind(alternative) {
                TyKind::Literal(name) => Some(name.get(self.ctx).to_string()),
                _ => None,
            })
            .collect();
        if let Some(names) = names {
            if names.iter().any(|name| name == "name") {
                self.facts.reads_function_name = true;
            }
            if names.iter().any(|name| name == "length") {
                self.facts.reads_function_length = true;
            }
            self.read_builtins(reader, |key| names.iter().any(|name| key.named(name)));
        } else if key == Ty::SYMBOL {
            self.read_builtins(reader, |key| matches!(key, BuiltinKey::Symbol(_)));
        } else if !self.reads_enumerable_keys(reader) {
            self.facts.reads_function_name = true;
            self.facts.reads_function_length = true;
            self.read_builtins(reader, |_| true);
        }
    }

    /// Whether `reader` is a `runtime.ts` function, which reads computed keys and key lists only
    /// for enumerable own properties and replacer lists (see [Self::read_key]).
    fn reads_enumerable_keys(&self, reader: InstanceId) -> bool {
        crate::modules::in_runtime(&self.index.view(self.instances[reader].template).name)
    }

    fn is_index(&self, key: Ty) -> bool {
        matches!(
            self.types.kind(key),
            TyKind::Number | TyKind::NumberLiteral(_) | TyKind::Int32 | TyKind::Integer(_)
        )
    }

    /// `receiver[key] = value`. A key that is not an index can name a conversion method.
    /// Writing a symbol key (such as `Symbol.iterator = null`) can also disable iteration even
    /// without a boxed guest function.
    pub(super) fn write_member(&mut self, receiver: Ty, key: Ty, value: Ty) -> Result<()> {
        self.write_cell_indexed(receiver, key, value);
        if self.is_index(key) {
            return Ok(());
        }
        if key == Ty::SYMBOL {
            self.request_runtime()?;
        }
        self.place(value)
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
                self.eval_expr(s, index)?;
            }
            self.sparse_writes |= self.type_may_be_array(obj_ty);
        } else {
            self.eval_children(s, expr, None)?;
        }
        Ok(Ty::BOOLEAN)
    }

    /// Records that a value reaches `home` and that the runtime reads each of its built-in
    /// functions: the iteration protocol calls a generator's methods without naming them.
    pub(super) fn read_home(&mut self, reader: InstanceId, home: Home) {
        self.facts.homes.insert(Homes::of(&[home]));
        for (template, first) in self.index.builtins().zip(&mut self.builtin_readers) {
            if let TemplateKind::Builtin(builtin) = self.index.view(template).kind
                && first.is_none()
                && builtin.home == home
            {
                *first = Some(reader);
            }
        }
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
                    self.eval_expr(s, e)?;
                }
                Literal(_) | Dynamic(None) | Length(None) => {}
            }
        }
        self.observe_reflectively(s.inst, op, Some(&operands))
    }

    /// The built-in functions `op` observes. `operands` are its evaluated operands, or `None`
    /// when a boxed built-in function calls it with any. A descriptor of a key carries the value
    /// of the property it names, a key test shows whether it is installed, and a definition of a
    /// key keeps the attributes it omits, so each reads its key as a computed read does; a
    /// definition of several reads the names its properties object holds. Own key lists show
    /// the installed names, symbols, or both. An installed descriptor or prototype stores any
    /// value where conversions look.
    pub(super) fn observe_reflectively(
        &mut self,
        reader: InstanceId,
        op: perry_mir::Intrinsic,
        operands: Option<&[(&Expr, Ty)]>,
    ) -> Result<()> {
        use perry_mir::Intrinsic::{
            JsonCreate, JsonDefineProperties, JsonDefineProperty, JsonDescriptor, JsonDescriptors,
            JsonHasProperty, JsonNames, JsonOwnKeys, JsonSetPrototype, JsonSymbols,
        };
        let second = operands.map(|operands| operands.get(1).copied());
        let lists = !self.reads_enumerable_keys(reader);
        match op {
            JsonDescriptor | JsonHasProperty | JsonDefineProperty => match second.flatten() {
                Some((index, key)) => self.read_key(reader, index, key),
                None => {
                    self.facts.reads_function_name = true;
                    self.facts.reads_function_length = true;
                    self.read_builtins(reader, |_| true);
                }
            },
            JsonDefineProperties | JsonCreate => match second {
                Some(None) => {}
                Some(Some((_, properties))) => self.read_fields(reader, properties),
                None => self.read_builtins(reader, |_| true),
            },
            JsonNames if lists => {
                self.facts.reads_function_name = true;
                self.facts.reads_function_length = true;
                self.read_builtins(reader, |key| !matches!(key, BuiltinKey::Symbol(_)));
            }
            JsonSymbols if lists => {
                self.read_builtins(reader, |key| matches!(key, BuiltinKey::Symbol(_)));
            }
            JsonOwnKeys | JsonDescriptors if lists => {
                self.facts.reads_function_name = true;
                self.facts.reads_function_length = true;
                self.read_builtins(reader, |_| true);
            }
            _ => {}
        }
        if matches!(
            op,
            JsonDefineProperty | JsonDefineProperties | JsonCreate | JsonSetPrototype
        ) {
            self.place(Ty::DYNAMIC)?;
        }
        Ok(())
    }

    /// Records that `reader` reads the built-in functions the field names of `object` name, or
    /// any when its fields are not known.
    fn read_fields(&mut self, reader: InstanceId, object: Ty) {
        let stripped = self.types.strip_nullish(object).0;
        match self.object_props_of(stripped) {
            Some(props) => {
                let names: Vec<String> = props
                    .iter()
                    .map(|prop| self.types.name_str(prop.name).to_string())
                    .collect();
                self.read_builtins(reader, |key| names.iter().any(|name| key.named(name)));
            }
            None if self.reads_enumerable_keys(reader) => {}
            None => self.read_builtins(reader, |_| true),
        }
    }

    /// `value instanceof C`: lowering tests a built-in class by its name and reads the binding
    /// of a source class only.
    pub(super) fn eval_instance_of(
        &mut self,
        s: &mut EvalState<'h>,
        value: &'h Expr,
        class: Option<&'h Expr>,
    ) -> Result<Ty> {
        self.eval_expr(s, value)?;
        if let Some(class) = class.filter(|class| hir_compat::global_name(class).is_none()) {
            self.eval_expr(s, class)?;
        }
        Ok(Ty::BOOLEAN)
    }

    /// Boxes each built-in function whose name a dynamic value reads and whose home dynamic
    /// values reach, and each such static method of a class whose constructor is a dynamic
    /// value. These facts only grow, so the order in which they arrive does not matter.
    pub(super) fn activate_builtins(&mut self) -> Result<()> {
        loop {
            let homes = self.facts.homes;
            let mut rows: Vec<_> = self
                .index
                .builtins()
                .zip(&self.builtin_readers)
                .filter_map(|(template, &reader)| match self.index.view(template).kind {
                    TemplateKind::Builtin(builtin) if builtin.homes().intersects(homes) => {
                        Some((template, reader?))
                    }
                    _ => None,
                })
                .collect();
            for class in self.index.classes.values() {
                if class
                    .identity_template()
                    .is_some_and(|template| self.facts.dynamic.contains(template.index()))
                {
                    rows.extend(class.statics.iter().filter_map(|&(_, template)| {
                        Some((template, self.static_readers[template]?))
                    }));
                }
            }
            let before = self.facts.homes;
            let mut extra = Vec::new();
            for &(template, reader) in &rows {
                if let TemplateKind::Builtin(builtin) = self.index.view(template).kind {
                    use crate::engine::boundary::BoxedBuiltin::*;
                    let needed: &[Home] = match builtin.action {
                        ArrayIterator(_) | BytesIterator(_) => {
                            &[Home::ArrayIteratorPrototype, Home::IteratorPrototype]
                        }
                        StringIterator => &[Home::StringIteratorPrototype, Home::IteratorPrototype],
                        CollectionIterator => {
                            &[Home::CollectionIteratorPrototype, Home::IteratorPrototype]
                        }
                        _ if builtin.home == Home::GeneratorPrototype => &[Home::IteratorPrototype],
                        _ => &[],
                    };
                    for &home in needed {
                        extra.push((reader, home));
                    }
                }
            }
            for (reader, home) in extra {
                self.read_home(reader, home);
            }
            for (template, reader) in rows {
                self.boxed_arm(template.uncaptured(), reader)?;
            }
            if self.facts.homes == before {
                break;
            }
        }
        Ok(())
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
