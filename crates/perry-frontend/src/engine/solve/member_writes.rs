//! Member writes: assignments to properties and elements, class fields and setters.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_member_assignment(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        (object, receiver): (&'h Expr, Ty),
        key: hir_compat::MemberKey<'h>,
        value: &'h Expr,
    ) -> Result<Ty> {
        let receiver = self.types.strip_nullish(receiver).0;
        let setter = match key.name() {
            Some(name) => self.member_function(receiver, BuiltinKey::Setter(name))?,
            None => None,
        };
        if let Some(template) = setter
            && !self.hides_builtin(s.inst, object, receiver, key.name())
        {
            let ty = self.eval_expr(s, value)?;
            let target = self.request_instance(
                InstanceReq::new(template, &[ty], Some(s.inst))
                    .receiver(Some(Receiver::Object(self.types.widened(receiver)))),
            )?;
            let resolution = SiteResolution::Accessor(MemberCall::Set(target));
            self.record_site(s.inst, expr, resolution);
            return Ok(ty);
        }
        let key_type = self.eval_key(s, key)?;
        let declared = self.declared_type(receiver);
        let entry = match self.types.layout(declared) {
            Some(Layout::Object { index, .. }) => index,
            _ => None,
        };
        let slot = match (self.types.kind(receiver), key.name()) {
            (kind, _) if kind.is_array() && self.is_index(key_type) => self.array_context(receiver),
            (TyKind::Layout(Layout::Object { .. } | Layout::Instance { .. }), Some(name)) => {
                builtins::property_type(self.types, declared, name)
            }
            _ => None,
        };
        let context = (slot.or(entry)).and_then(|ty| self.types.literal_context(ty));
        let ty = self.eval_expected(s, value, context)?;
        let property = match key {
            hir_compat::MemberKey::Computed(index, _) => {
                self.indexed_property(receiver, hir_compat::tuple_position(index), key_type)
            }
            hir_compat::MemberKey::Named(name, _) => (!(name == "length"
                && self.type_may_be_array(receiver))
                && self.native_properties(receiver))
            .then_some(Ty::DYNAMIC),
        };
        let typed = |ty| self.types.kind(ty).typed_array().is_some();
        let native_element = typed(receiver) && self.is_index(key_type) && property.is_none();
        if !native_element && self.may_be_object(ty) && !self.runs_natively(s.inst) {
            let dynamic = receiver == Ty::DYNAMIC;
            let length = self.may_name(key_type, |name| name == "length")
                && (dynamic || self.type_may_be_array(receiver));
            let receivers = self.types.alternatives(receiver);
            if length || receivers.iter().copied().any(typed) {
                self.facts.flags.coerces_indexed_property = true;
                self.make_dynamic(ty);
            } else if dynamic {
                self.facts.flags.assigns_object_to_dynamic = true;
            }
        }
        if native_element || key.name() == Some("length") && self.type_may_be_array(receiver) {
            self.convert_to_primitive(s.inst, ty)?;
            self.note_element_write(receiver);
            return Ok(ty);
        }
        self.write_member(s.inst, receiver, (key, key_type), ty)?;
        // A class value is its constructor object, which holds the static members and inherits
        // from the constructor of the class it extends.
        let mut constructor = false;
        let mut inherits_builtin = false;
        for &alternative in self.types.alternatives(receiver) {
            if let Some(Layout::Function(Callee::Constructor(class))) =
                self.types.layout(alternative)
            {
                constructor = true;
                inherits_builtin |= self.extends_builtin(class);
            }
        }
        // A write looks the key up along the prototype chain, where a frozen built-in member
        // makes it throw: the chain of a dynamic value, or of a class that extends a built-in.
        let native = property == Some(Ty::DYNAMIC) && !self.type_may_be_array(receiver);
        let reaches_builtins = receiver == Ty::DYNAMIC || inherits_builtin || native;
        if reaches_builtins {
            self.record_key(s.inst, receiver, (key, key_type), MemberRead::Integrity);
        }
        if inherits_builtin {
            self.note_dynamic_mutation(s.inst);
        }
        // A write to an error goes to the own properties of its dynamic view.
        let error = self.error_write(receiver, key.name());
        let reflective = constructor
            || error
            || native
            || key.name().is_none() && self.types.class_of(receiver).is_some();
        if reflective {
            self.make_dynamic(receiver);
        }
        let boxed = property == Some(Ty::DYNAMIC)
            || property.is_none() && self.boxed_item(receiver, key)
            || receiver == Ty::DYNAMIC
            || self.empty_record(receiver)
            || reflective;
        if boxed {
            self.record_site(s.inst, expr, SiteResolution::DynamicMember(None));
            self.record_coercion(s.inst, value, ty, Ty::DYNAMIC);
            return Ok(ty);
        }
        if let Some(name) = key.name() {
            self.assign_property(s, expr, receiver, name, value, ty)?;
        } else if let hir_compat::MemberKey::Computed(index, _) = key
            && let position = hir_compat::tuple_position(index).map(|i| i.to_string())
            && let Some(stored) = self.write_field(receiver, position.as_deref(), ty)
        {
            self.record_coercion(s.inst, value, ty, stored);
        } else if let Some(entry) = property.or(entry) {
            self.record_coercion(s.inst, value, ty, entry);
        } else if self.is_index(key_type) || key_type == Ty::DYNAMIC {
            self.coerce_array_write(s.inst, receiver, std::slice::from_ref(value), &[ty]);
        }
        Ok(ty)
    }

    fn boxed_item(&mut self, receiver: Ty, key: hir_compat::MemberKey<'h>) -> bool {
        let Some(index) = key.expression() else {
            return false;
        };
        let position = hir_compat::tuple_position(index);
        let slot = builtins::index_type(self.types, receiver, position);
        self.types.item(receiver, slot) == Item::Boxed
    }

    pub(super) fn coerce_numeric(&mut self, reader: InstanceId, ty: Ty) -> Result<Ty> {
        self.convert_to_primitive(reader, ty)?;
        Ok(self.numeric_result(ty))
    }

    pub(super) fn numeric_result(&mut self, ty: Ty) -> Ty {
        match ty {
            Ty::BIGINT | Ty::DYNAMIC | Ty::BOTTOM => ty,
            _ if self.types.alternatives(ty).contains(&Ty::BIGINT) => {
                let (present, _) = self.types.strip_nullish(ty);
                self.types.join(present, Ty::NUMBER)
            }
            _ if self.types.may_reference(ty) => Ty::DYNAMIC,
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
        s: &EvalState,
        site: &'h Expr,
        obj_def: Ty,
        property: &str,
        value: &'h Expr,
        val_ty: Ty,
    ) -> Result<()> {
        let val_ty = self.escaping_type(val_ty);
        let field_ty = match self.types.layout(obj_def) {
            Some(Layout::Object { .. }) => {
                let declared = builtins::property_type(self.types, obj_def, property);
                let Some(declared) = declared else {
                    self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                    self.record_coercion(s.inst, value, val_ty, Ty::DYNAMIC);
                    return Ok(());
                };
                (self.write_field(obj_def, Some(property), val_ty)).unwrap_or(declared)
            }
            Some(Layout::Instance { class, .. }) => {
                if self.instance_field(class, property).is_some() {
                    self.write_class_field(s.inst, class, property, value, val_ty)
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
                    let id = self.class_insts[class].class;
                    let getter = (self.index).prototype_member(id, property, MemberKind::Getter);
                    // The runtime refuses the write once it finds the accessor on the prototype.
                    if getter.is_some() {
                        self.make_dynamic(obj_def);
                    }
                    let name = self.types.intern_name(property);
                    if self.facts.assigned.insert(name.index()) {
                        self.facts.mark(Fact::Flag(Flag::Assigned(name)));
                    }
                    self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                    self.record_coercion(s.inst, value, val_ty, Ty::DYNAMIC);
                    return Ok(());
                }
            }
            _ => {
                let slot = builtins::property_type(self.types, obj_def, property)
                    .or_else(|| self.types.unlisted_slot(obj_def, val_ty));
                let Some(slot) = slot else {
                    self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                    self.record_coercion(s.inst, value, val_ty, Ty::DYNAMIC);
                    return Ok(());
                };
                let target = (self.write_field(obj_def, Some(property), val_ty)).unwrap_or(slot);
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
        name: &str,
        value: &Expr,
        ty: Ty,
    ) -> Ty {
        let object = self.class_insts[class].ty;
        let slot = self.instance_field(class, name).unwrap_or(Ty::BOTTOM);
        let storage = self.types.normalize_for_storage(ty);
        if !self.types.is_open(storage) || self.types.is_open(slot) {
            self.write_field(object, Some(name), storage);
        }
        let stored = self.instance_field(class, name).unwrap_or(storage);
        if self.needs_array_properties(inst_id, stored, self.operand(value).origin) {
            self.write_field(object, Some(name), Ty::DYNAMIC);
        }
        if self
            .index
            .class(self.class_insts[class].class)
            .identity_template()
            .is_some_and(|template| self.facts.query(inst_id, Flag::Dynamic(template)))
        {
            self.record_coercion(inst_id, value, ty, Ty::DYNAMIC);
        }
        self.instance_field(class, name).unwrap_or(storage)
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
        (field, key): (hir_compat::MemberKey<'_>, Ty),
        value: Ty,
    ) -> Result<()> {
        let indexed = self.may_index(key);
        if indexed {
            self.infer_element_write(receiver, &[value]);
        }
        if indexed || self.may_name(key, |name| name == "length") {
            self.note_element_write(receiver);
        }
        if receiver == Ty::DYNAMIC || self.types.kind(receiver).is_array() && !self.is_index(key) {
            self.note_dynamic_mutation(reader);
        }
        if self.is_index(key) {
            return Ok(());
        }
        self.note_protocol_write(reader, field.expression(), key);
        if matches!(self.types.layout(receiver), Some(Layout::Object { .. }))
            && (!matches!(self.types.kind(key), TyKind::Literal(_))
                || self.may_name(key, events::conversion_key))
        {
            self.observe_exception(receiver);
        }
        self.place(value)
    }
}
