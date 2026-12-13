//! Member writes: assignments to properties and elements, class fields and setters.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_member_assignment(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        receiver: Ty,
        key: hir_compat::MemberKey<'h>,
        value: &'h Expr,
    ) -> Result<Ty> {
        let receiver = self.types.strip_nullish(receiver).0;
        let key_type = match key {
            hir_compat::MemberKey::Named(name, _) => self.types.literal(self.ctx, name),
            hir_compat::MemberKey::Computed(index, _) => self.eval_key(s, index)?,
        };
        let ty = if self.is_index(key_type)
            && let TyKind::Array(element) = self.types.kind(receiver)
            && matches!(value, Expr::Array(..) | Expr::Object(..))
        {
            self.contextual_literal(s, value, element)?
        } else {
            self.eval_expr(s, value)?
        };
        let property_key = match key {
            hir_compat::MemberKey::Computed(index, _) => {
                self.dynamic_index(receiver, index, key_type)
            }
            // Compiled built-in method calls require the original prototype member.
            hir_compat::MemberKey::Named(name, _) => {
                self.indexed_object(receiver)
                    && name != "length"
                    && self.builtin_member(receiver, name).is_none()
            }
        };
        if builtins::typed_array(self.ctx, self.decls, self.types.kind(receiver)).is_some()
            && self.is_index(key_type)
            && !property_key
            || key.name() == Some("length") && self.type_may_be_array(receiver)
        {
            self.convert_to_primitive(s.inst, ty)?;
            self.note_element_write(receiver);
            return Ok(ty);
        }
        self.write_member(s.inst, receiver, key_type, ty)?;
        // A class value is its constructor object, which holds the static members and inherits
        // from the constructor of the class it extends.
        let mut constructor = false;
        let mut inherits_builtin = false;
        for &alternative in self.types.alternatives(&receiver) {
            if let TyKind::ClassConstructor(class) = self.types.kind(alternative) {
                constructor = true;
                inherits_builtin |= self.extends_builtin(class);
            }
        }
        // A write looks the key up along the prototype chain, where a frozen built-in member
        // makes it throw: the chain of a dynamic value, or of a class that extends a built-in.
        let reaches_builtins = receiver == Ty::DYNAMIC || inherits_builtin;
        if reaches_builtins {
            match key {
                hir_compat::MemberKey::Named(name, _) => {
                    let homes = self.member_homes(receiver);
                    self.observe_builtins(s.inst, homes, name);
                }
                hir_compat::MemberKey::Computed(index, _) => {
                    self.observe_key(s.inst, index, key_type);
                }
            }
        }
        if receiver == Ty::DYNAMIC || self.types.has_func(receiver) || constructor {
            self.note_function_write(receiver, key_type);
        }
        if inherits_builtin {
            self.note_dynamic_mutation(s.inst);
        }
        // A write to an error goes to the own properties of its dynamic view.
        let error = self.error_write(receiver, key.name());
        if constructor || error {
            self.make_dynamic(receiver);
        }
        if property_key
            || receiver == Ty::DYNAMIC
            || constructor
            || self.dict_cell(receiver)
                && matches!(
                    self.resolve_cell_read(s.inst, receiver),
                    Ty::OPEN | Ty::DYNAMIC
                )
            || self.empty_record(receiver)
            || key.name().is_none() && matches!(self.types.kind(receiver), TyKind::ClassInst(_))
            || error
        {
            self.record_site(s.inst, expr, SiteResolution::DynamicMember(None));
            self.record_coercion(s.inst, value, ty, Ty::DYNAMIC);
            return Ok(ty);
        }
        if let Some(name) = key.name() {
            self.assign_property(s, expr, receiver, name, value, ty)?;
        } else if let Some((_, entry)) =
            crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                .dictionary(receiver)
        {
            self.record_coercion(s.inst, value, ty, entry);
        } else if self.is_index(key_type) || key_type == Ty::DYNAMIC {
            self.coerce_array_write(s.inst, receiver, std::slice::from_ref(value), &[ty]);
        }
        Ok(ty)
    }

    pub(super) fn numeric_result(&mut self, ty: Ty) -> Ty {
        match ty {
            Ty::BIGINT | Ty::DYNAMIC | Ty::BOTTOM => ty,
            _ if self.types.alternatives(&ty).contains(&Ty::BIGINT) => {
                let (present, _) = self.types.strip_nullish(ty);
                self.types.join(present, Ty::NUMBER)
            }
            _ => Ty::NUMBER,
        }
    }

    /// Whether the root of the heritage of `class` extends a built-in class, or a class that an
    /// expression chooses, whose constructor the constructor of `class` inherits from.
    pub(super) fn extends_builtin(&self, class: ClassId) -> bool {
        self.index.ancestry(class).last().is_some_and(|root| {
            let declaration = self.index.class(root).declaration;
            declaration.extends_name.is_some() || declaration.extends_expr.is_some()
        })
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
            TyKind::Object { index, .. } => {
                let declared =
                    builtins::property_type(self.ctx, self.decls, self.types, obj_def, property);
                let Some(declared) = declared else {
                    self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                    self.record_coercion(s.inst, value, val_ty, Ty::DYNAMIC);
                    return Ok(());
                };
                if index.is_none()
                    && val_ty != Ty::BOTTOM
                    && self.types.is_nullish_only(declared)
                    && !self.types.accepts(declared, val_ty)
                {
                    Ty::DYNAMIC
                } else {
                    if (self.types.has_func(val_ty) || self.types.has_func(declared))
                        && val_ty != Ty::BOTTOM
                        && !self.types.accepts(declared, val_ty)
                    {
                        let err = Diagnostic::unsupported(format!(
                            "reassigning function property '{property}' on an object literal is not supported yet"
                        ));
                        return Err(self.annotate_expr_error(s, err, 0));
                    }
                    declared
                }
            }
            TyKind::ClassInst(class) => {
                if let Some(loc) = self.class_field_loc(class, property) {
                    self.write_class_field(s.inst, class, loc, value, val_ty)
                } else if val_ty != Ty::BOTTOM
                    && let Some(setter) =
                        self.request_accessor(s.inst, class, property, Some(val_ty))?
                {
                    self.record_site(
                        s.inst,
                        site,
                        SiteResolution::Accessor(MemberCall::Set(setter)),
                    );
                    return Ok(());
                } else {
                    self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                    self.record_coercion(s.inst, value, val_ty, Ty::DYNAMIC);
                    return Ok(());
                }
            }
            _ => {
                let target =
                    builtins::property_type(self.ctx, self.decls, self.types, obj_def, property)
                        .unwrap_or(val_ty);
                self.clear_site(s.inst, site);
                self.record_coercion(s.inst, value, val_ty, target);
                return Ok(());
            }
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
                    self.facts.merge_layouts(self.types, prior, element);
                    storage = existing;
                }
                TyKind::Array(declared) => {
                    self.write_cell(element, declared);
                    storage = existing;
                }
                _ => {}
            }
        }
        self.constrain_slot_layout(inst_id, loc, ty);
        if !self.types.is_open(storage) || self.types.is_open(existing) {
            self.write_joined(inst_id, loc, storage);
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
        if !self.reads_enumerable_keys(reader) && self.may_name(key, &["then"]) {
            self.facts.observe_dynamic_source(DynamicSource::ThenWrite);
        }
        if self.may_index(key) || self.may_name(key, &["length"]) {
            self.note_element_write(receiver);
        }
        if receiver == Ty::DYNAMIC || self.types.kind(receiver).is_array() && !self.is_index(key) {
            self.note_dynamic_mutation(reader);
        }
        self.infer_element_write(receiver, Some(key), &[value]);
        if self.is_index(key) {
            return Ok(());
        }
        self.note_symbol_key(reader, receiver, None, key);
        if !matches!(self.types.kind(key), TyKind::Literal(name) if !matches!(name.get(self.ctx).as_str(), "__proto__" | "toString" | "valueOf"))
            && matches!(self.types.kind(receiver), TyKind::Object { .. })
        {
            self.observe_exception(receiver);
        }
        self.place(value)
    }
}
