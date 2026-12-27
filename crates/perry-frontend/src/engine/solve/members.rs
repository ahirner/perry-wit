//! Property access, class fields, object spreads, collections, and function comparisons.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_children(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        boxed: &[&Expr],
    ) -> Result<()> {
        let mut result = Ok(());
        perry_hir::walker::walk_expr_children(expr, &mut |child| {
            if result.is_err() {
                return;
            }
            result = self.eval_expr(s, child).map(|ty| {
                if boxed.iter().any(|&operand| std::ptr::eq(operand, child)) {
                    self.make_dynamic(ty);
                }
            });
        });
        result
    }

    /// `String(object)` or a template part: a class instance's `toString` is resolved here,
    /// and ToString of any other object reads its methods as a dynamic value's properties.
    pub(super) fn eval_string_coerce(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        object: &'h Expr,
    ) -> Result<Ty> {
        let ty = self.eval_exact(s, object)?;
        self.clear_site(s.inst, expr);
        if matches!(self.types.kind(ty), TyKind::Literal(_) | TyKind::Never) {
            return Ok(ty);
        }
        if let Some(reason) = self.caught_reason(ty) {
            self.plan_exception_display(s, expr, reason)?;
            // The reflective fallback consumes the exception's boxed view. A typed
            // projection invokes its own method directly.
            if self.operand_may_call(s.inst, object, reason, true) {
                self.reflective_call(s.inst, Runtime::ToPrimitive, Some(&[(object, Ty::DYNAMIC)]))?;
            }
            return Ok(Ty::STRING);
        }
        let receiver = self.types.strip_nullish(ty).0;
        let method = self.types.class_of(receiver).and_then(|class| {
            let id = self.class_insts[class].class;
            let method = (self.index).prototype_member(id, "toString", MemberKind::Method)?;
            Some((class, method))
        });
        // A primitive converts as it is, and a built-in object through its `toString`.
        // ToString reads another object's `toString` and `valueOf` as a dynamic value's
        // properties, so its function fields are boxed for generated code to call.
        let target = if let Some((class, template)) = method {
            let (target, returned) = self.request_call(
                InstanceReq::new(template, &[], Some(s.inst))
                    .receiver(Some(Receiver::Class(class))),
            )?;
            (!self.may_be_object(returned)).then_some(target)
        } else {
            self.primitive_member(s.inst, ty, "string")?
        };
        if let Some(target) = target {
            self.record_site(
                s.inst,
                expr,
                SiteResolution::Accessor(MemberCall::Get(target)),
            );
        } else if self.may_be_object(ty) {
            if !self.native_error(receiver) {
                self.read_dynamic(s.inst, object, ty);
            }
            self.reflective_call(s.inst, Runtime::ToPrimitive, Some(&[(object, ty)]))?;
        }
        Ok(Ty::STRING)
    }

    pub(super) fn calls_accessor(&self, inst: InstanceId, access: &Expr) -> bool {
        let resolution = (self.index.expressions.index(access))
            .and_then(|site| self.inst_sites[inst].get(site)?.resolution);
        matches!(resolution, Some(SiteResolution::Accessor(_)))
            || hir_compat::Reference::of(access)
                .is_some_and(|reference| self.calls_accessor(inst, reference.object))
    }

    fn guarded_read(&mut self, path: &crate::narrowing::Path<'h>, mut ty: Ty) -> Ty {
        if let Some(excluded) = self.guards.excluded(path) {
            ty = self.types.exclude_absences(ty, excluded);
        }
        self.narrow_typeof(ty, path)
    }

    fn narrow_read(&mut self, inst: InstanceId, expr: &Expr, narrowed: Ty) -> Result<()> {
        let present = self.types.strip_nullish(narrowed).0;
        if !matches!(
            self.types.kind(present),
            TyKind::Void | TyKind::Bottom | TyKind::Never
        ) {
            self.site_mut(inst, expr)?.narrowed = Some(narrowed);
        }
        Ok(())
    }

    pub(super) fn eval_local_get(
        &mut self,
        s: &mut EvalState,
        id: LocalId,
        read: Option<&Expr>,
    ) -> Result<Ty> {
        let Some(lidx) = self.index.local_idx(id) else {
            return Ok(Ty::OPEN);
        };
        self.read_binding(s, lidx, read)
    }

    pub(super) fn read_binding(
        &mut self,
        s: &mut EvalState,
        lidx: LocalIdx,
        read: Option<&Expr>,
    ) -> Result<Ty> {
        let local = self.index.locals.rows[lidx];
        let id = local.id;
        if matches!(
            self.index.view(self.instances[s.inst].template).kind,
            TemplateKind::FieldInitializers(_)
        ) && let Some(Receiver::Class(class)) = s.receiver
            && let Some(ctor) = self.class_insts[class].ctor_inst
            && local.owner == self.instances[ctor].template
            && let Some(loc) = self.local_location(ctor, lidx)
        {
            return Ok(self.read_slot(s.inst, loc));
        }
        let Some(mut ty) = self.read_local_value(s.inst, lidx) else {
            return Ok(self.declared_local(s.inst, lidx));
        };
        if local.starts_undefined() && !self.guards.was_assigned(id) {
            if ty == Ty::BOTTOM {
                return Ok(Ty::VOID);
            }
            let declared = self.declared_local(s.inst, lidx);
            if local.infers_assignments()
                || local.declared_dynamic()
                || self.types.declares_undefined(declared)
            {
                self.write_local_value(s, lidx, Ty::VOID)?;
                ty = self.types.with_absences(ty, Absence::Undefined);
            }
        }
        if !self.guards.is_empty() {
            let stored = ty;
            let path = crate::narrowing::Path::local(id);
            ty = self.guarded_read(&path, ty);
            ty = self.narrow_instance_test(s.inst, ty, &path);
            if let Some(truth) = self.guards.array(&path) {
                ty = self.narrow_array(ty, truth);
            }
            if let Some(expr) = read
                && stored != ty
            {
                match ty {
                    Ty::NULL => {
                        self.record_site(s.inst, expr, SiteResolution::Literal(&Expr::Null))
                    }
                    Ty::VOID => {
                        self.record_site(s.inst, expr, SiteResolution::Literal(&Expr::Undefined))
                    }
                    _ => self.narrow_read(s.inst, expr, ty)?,
                }
            }
        }
        Ok(ty)
    }

    pub(super) fn eval_collection_constructor(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        constructor: crate::source::Constructor<'h>,
        expected: Option<Ty>,
    ) -> Result<Ty> {
        use crate::source::CollectionKind::{Map, Set};
        let kind = constructor.kind;
        let weak = constructor.name != kind.name();
        let name = shapes::TypeName::new(self.ctx, constructor.name.into());
        let class = Collection::named(self.ctx, name);
        let declared = if !constructor.types.is_empty() {
            let arguments = self.eval_type_args(s.inst, constructor.types);
            Some(self.types.collection(class, &arguments))
        } else {
            let expected = expected.map(|ty| {
                let present = self.types.strip_nullish(ty).0;
                self.declared_type(present)
            });
            expected.filter(|&ty| {
                constructor.args.is_empty()
                    && matches!(self.types.layout(ty), Some(Layout::Collection { class: declared, .. }) if declared == class)
                    && !self.types.is_open(ty)
            })
        };
        let input = match constructor.args.split_first() {
            None => None,
            Some((init, extra)) => {
                let context = if kind == Map
                    && matches!(init,Expr::Array(items,_) if items.iter().all(|e| matches!(e,Expr::Array(pair,_) if pair.len()==2)))
                {
                    let tuple = self.types.tuple(&[Ty::OPEN; 2]);
                    Some(self.types.array(tuple))
                } else {
                    None
                };
                let value = self.eval_expected(s, init, context)?;
                for arg in extra {
                    self.eval_expr(s, arg)?;
                }
                if self.settled(value) == Ty::BOTTOM {
                    return Ok(Ty::BOTTOM);
                }
                Some(value)
            }
        };
        let declared = declared.unwrap_or_else(|| {
            let slots = [Ty::DYNAMIC; 2];
            self.types
                .collection(class, &slots[..if kind == Map { 2 } else { 1 }])
        });
        let ty = if weak {
            self.created(s.inst, expr, declared)
        } else {
            self.created_collection(s.inst, expr, declared)?
        };
        let plan = if let Some(input) = input {
            let initializer = self.index.runtime_template(match kind {
                Map => "initializeMap",
                Set => "initializeSet",
            })?;
            let (target, _) =
                self.request_member(s.inst, expr, initializer, Some(ty), (vec![input], None))?;
            CollectionInit::Populate(target)
        } else if constructor.types.is_empty() {
            CollectionInit::Contextual
        } else {
            CollectionInit::Empty
        };
        let storage = if weak {
            CollectionStorage::Weak(kind)
        } else {
            CollectionStorage::Entries(ty)
        };
        self.record_site(s.inst, expr, SiteResolution::CollectionNew(storage, plan));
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

    /// Whether a slot of type `ty` holds a boxed value, which the runtime reads and writes.
    pub(super) fn is_boxed(&self, ty: Ty) -> bool {
        matches!(self.types.form(ty), TyKind::Dynamic | TyKind::Union(_)) && self.boxed_members(ty)
    }

    pub(super) fn boxed_members(&self, ty: Ty) -> bool {
        use crate::engine::types::UnionFamily;
        let reflective = |id: ClassInstId| self.class_insts[id].mode.reflective();
        let TyKind::Union(span) = self.types.kind(ty) else {
            return self.types.boxed_member(ty, reflective);
        };
        let mut members = self.types.ty_slice(span).to_vec();
        members.retain(|&member| member != Ty::NULL && member != Ty::VOID);
        self.types.union_family(&members, reflective) == UnionFamily::Boxed
    }

    pub(super) fn record_shape(&mut self, ty: Ty) -> Option<Ty> {
        self.types.closed_record(ty).map(|_| ty)
    }

    pub(super) fn empty_record(&self, ty: Ty) -> bool {
        self.types
            .closed_record(ty)
            .is_some_and(|props| self.types.object_slice(props).is_empty())
    }

    pub(super) fn eval_key(
        &mut self,
        s: &mut EvalState,
        key: hir_compat::MemberKey<'h>,
    ) -> Result<Ty> {
        match key {
            hir_compat::MemberKey::Named(name, _) => Ok(self.types.literal(self.ctx, name)),
            hir_compat::MemberKey::Computed(index, _) => {
                let ty = self.eval_exact(s, index)?;
                self.convert_to_primitive(s.inst, ty)?;
                Ok(ty)
            }
        }
    }

    pub(super) fn builtin_member(&mut self, receiver: Ty, property: &str) -> Option<Homes> {
        let mut homes = self.receiver_homes(receiver);
        homes.insert(Homes::of(&[Home::ObjectPrototype]));
        self.index.builtin_at(homes, property).map(|_| homes)
    }

    fn receiver_homes(&mut self, receiver: Ty) -> Homes {
        let mut homes = Homes::default();
        for ty in self.types.alternatives(receiver).to_vec() {
            homes.insert(self.direct_homes(self.types.kind(ty)));
        }
        homes
    }

    /// Whether guest code may hide the built-in member `name` of `object`, or its built-in
    /// prototype without a name.
    pub(super) fn hides_builtin(
        &mut self,
        reader: InstanceId,
        object: &Expr,
        receiver: Ty,
        name: Option<&str>,
    ) -> bool {
        // The runtime rejects own properties and other prototypes of a promise.
        if !self.may_be_object(receiver)
            || self.types.kind(receiver).is_promise()
            || self.runs_natively(reader)
            || self.index.keeps_originals(self.instances[reader].template)
        {
            return false;
        }
        let prototypes = self.receiver_homes(receiver);
        let reached = self.facts.reaches(reader, prototypes);
        let member = name.map(|name| self.types.intern_name(name));
        origins::Probe::guarding(self.types, receiver, member, reached)
            .is_some_and(|probe| self.has_property(reader, self.operand(object).origin, probe))
    }

    pub(super) fn native_properties(&self, receiver: Ty) -> bool {
        use perry_mir::ValueKind::*;
        let kind = self.types.kind(receiver);
        kind.is_array()
            || self.iterable_record(kind).is_some()
            || kind.home().is_some_and(|home| {
                perry_mir::ValueKind::of_home(home).is_some_and(|kind| {
                    kind.typed_array().is_some()
                        || matches!(
                            kind,
                            Date | ByteBuffer | DataView | Url | WeakCollection | WeakRef
                        )
                })
            })
    }

    pub(super) fn may_inherit_elements(&mut self, reader: InstanceId, object: &Expr) -> bool {
        !self.runs_natively(reader)
            && self.has_property(
                reader,
                self.operand(object).origin,
                origins::Probe::Prototype(Property::Element),
            )
    }

    pub(super) fn eval_index(
        &mut self,
        s: &mut EvalState,
        site: &'h Expr,
        object: &'h Expr,
        obj_ty: Ty,
        index: &'h Expr,
        byte_offset: u32,
    ) -> Result<Ty> {
        let (obj_def, _) = self.types.strip_nullish(obj_ty);
        self.check_timer_member(obj_def, byte_offset)?;
        let key = hir_compat::MemberKey::Computed(index, byte_offset);
        let idx_ty = self.eval_key(s, key)?;
        if idx_ty == Ty::NEVER {
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::NEVER);
        }
        if idx_ty == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        let obj_ty = self.settled(obj_ty);
        if matches!(obj_ty, Ty::BOTTOM | Ty::NEVER) {
            return Ok(obj_ty);
        }
        if let TyKind::Literal(name) = self.types.kind(idx_ty) {
            let name = name.get(self.ctx);
            let name = name.as_str();
            let stripped = self.types.strip_nullish(obj_ty).0;
            let class = self.types.class_of(stripped);
            if let Some(ty) = self.member_type(s.inst, site, stripped, name, class)? {
                return Ok(ty);
            }
        }
        let receiver = self.types.strip_nullish(obj_ty).0;
        let position = hir_compat::tuple_position(index);
        let property = self.indexed_property(receiver, position, idx_ty);
        if let Some(field) = property
            && field != Ty::DYNAMIC
        {
            return Ok(field);
        }
        let indexed = builtins::index_type(self.types, receiver, position);
        let inherited = self.types.kind(receiver).is_array()
            && self.is_index(idx_ty)
            && self.may_inherit_elements(s.inst, object);
        if property.is_some()
            || inherited
            || self.native_error(receiver)
            || indexed.is_none() && !self.may_be_object(receiver)
            || idx_ty == Ty::SYMBOL
            || matches!(index, Expr::WellKnownSymbol(_))
        {
            if let Some(value) = indexed
                && self.may_index(idx_ty)
            {
                self.make_dynamic(value);
            }
            self.reach_homes(receiver);
            self.record_key(s.inst, receiver, (key, idx_ty), MemberRead::Exact);
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        let is_class = self.types.alternatives(obj_def).iter().any(|&a| {
            matches!(
                self.types.layout(a),
                Some(Layout::Instance { .. } | Layout::Function(Callee::Constructor(_)))
            )
        });
        let item = self.types.item(receiver, indexed);
        let boxed = item == Item::Boxed || self.boxed_members(receiver);
        if boxed || is_class {
            self.record_key(s.inst, receiver, (key, idx_ty), MemberRead::Exact);
            if !self.is_index(idx_ty) {
                self.reach_homes(receiver);
                if !matches!(
                    self.types.kind(idx_ty),
                    TyKind::String | TyKind::Literal(_) | TyKind::Symbol
                ) {
                    self.record_coercion(s.inst, index, idx_ty, Ty::DYNAMIC);
                }
            }
        }
        if boxed || is_class {
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
        }
        if let Some(Layout::Array(element)) = self.types.layout(receiver)
            && self.is_index(idx_ty)
            && self.guards.presence(site).is_some()
        {
            return Ok(element);
        }
        if is_class {
            self.make_dynamic(obj_def);
            return Ok(Ty::DYNAMIC);
        }
        let result = match item {
            Item::Slot(slot) => slot,
            Item::Boxed => Ty::DYNAMIC,
            Item::Builtin | Item::Unknown => Ty::OPEN,
        };
        Ok(
            if position.is_some() && matches!(self.types.layout(receiver), Some(Layout::Tuple(_))) {
                result
            } else {
                self.types.with_absences(result, Absence::Undefined)
            },
        )
    }

    pub(super) fn eval_member(
        &mut self,
        s: &mut EvalState,
        site: &'h Expr,
        reference: hir_compat::Reference<'h>,
    ) -> Result<Ty> {
        use hir_compat::{Access::*, MemberKey::*};
        self.clear_site(s.inst, site);
        let hir_compat::Reference {
            object,
            key,
            access,
        } = reference;
        if let (Read, Named(property, _)) = (access, key) {
            // A built-in constructor's `prototype` reaches the homes of its instances only.
            if let Some(class) = crate::engine::boundary::builtin_prototype(site) {
                self.facts.flags.reads_prototype = true;
                self.facts.reach(Homes::instance(class));
                return Ok(Ty::DYNAMIC);
            }
            if matches!(object, Expr::ClassRef(_)) {
                if let Some((local, _)) = self.index.expressions.static_field(object) {
                    return self.read_binding(s, local, Some(site));
                }
                let constructor = self.eval_expr(s, object)?;
                self.make_dynamic(constructor);
                let homes = self.member_homes(constructor);
                self.read_builtins_at(s.inst, homes, property);
                self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                return Ok(Ty::DYNAMIC);
            }
            if property == "length"
                && let Expr::LocalGet(id) = object
                && Some(ArgumentsUse::Count(*id))
                    == self.index.view(self.instances[s.inst].template).arguments
            {
                self.record_site(s.inst, site, SiteResolution::Local(*id));
                return self.eval_expr(s, object);
            }
        }
        let receiver = self.eval_object(s, object, key)?;
        if self.types.is_nullish_only(receiver) {
            // Evaluation builds the reference before GetValue or PutValue fails.
            // A computed key expression runs, but ToPropertyKey does not.
            for operand in reference.operands().skip(1) {
                self.eval_expr(s, operand)?;
            }
            self.record_site(s.inst, site, SiteResolution::NullishReceiver);
            return Ok(Ty::NEVER);
        }
        let receiver = match access {
            Read => receiver,
            Delete => self.as_list(receiver),
            Assign(_) | Update { .. } => {
                let position = key.expression().and_then(hir_compat::tuple_position);
                let key = position.map_or(Property::Index, Property::item);
                let write = Selector::Member(property::Part::Data, key);
                self.reshape(receiver, write.needs(self.types))
            }
        };
        match access {
            Assign(value) => {
                return self.eval_member_assignment(s, site, (object, receiver), key, value);
            }
            Delete => return self.eval_delete(s, receiver, key),
            Read | Update { .. } => {}
        }
        let previous = match key {
            Named(name, offset) => self.read_property(s, site, object, receiver, name, offset)?,
            Computed(index, offset) => {
                let element = if key.iterated() {
                    let resolved = self.settled(receiver);
                    self.iteration_of(s.inst, resolved, object)?.element()
                } else {
                    None
                };
                let value = self.eval_index(s, site, object, receiver, index, offset)?;
                if let Some(element) = element.filter(|_| value == Ty::DYNAMIC) {
                    self.make_dynamic(element);
                }
                value
            }
        };
        if !matches!(access, Update { .. }) {
            return Ok(previous);
        }
        let updated = self.coerce_numeric(s.inst, previous)?;
        let receiver = self.types.strip_nullish(receiver).0;
        let key_type = match key {
            Named(name, _) => self.types.literal(self.ctx, name),
            Computed(index, _) => self.operand(index).ty,
        };
        self.write_member(s.inst, receiver, (key, key_type), updated)?;
        Ok(updated)
    }

    fn read_property(
        &mut self,
        s: &mut EvalState,
        site: &'h Expr,
        object: &'h Expr,
        obj_ty: Ty,
        property: &'h str,
        byte_offset: u32,
    ) -> Result<Ty> {
        // The read of a value that is not yet known, or that never exists, is alike.
        if matches!(obj_ty, Ty::BOTTOM | Ty::NEVER) {
            return Ok(obj_ty);
        }
        let (stripped, _) = self.types.strip_nullish(obj_ty);
        self.check_timer_member(stripped, byte_offset)?;
        self.check_standard_member(s.inst, stripped, property, byte_offset)?;
        if matches!(property, "payload" | "val")
            && (self.types.caught_reason(stripped).is_some()
                || stripped == self.types.native(Home::ErrorPrototype))
        {
            return Err(Diagnostic::unsupported(format!(
                "property {property} is not supported on Error yet"
            ))
            .with_fallback_span(self.hir.locations.member_span(byte_offset)));
        }
        if let Some(path) = crate::narrowing::path(object)
            && let Some(arms) = self.guarded_alternatives(&path, stripped)
            && let Some(payload) = self.guarded_payload(s.inst, object, &arms, property)
        {
            if property == "val" {
                self.site_mut(s.inst, site)?.narrowed = Some(payload);
                let tags: Vec<_> = (arms.iter())
                    .map(|&arm| builtins::property_type(self.types, arm, "tag").unwrap_or(Ty::OPEN))
                    .collect();
                let tags = self.types.type_list(&tags);
                self.record_site(s.inst, site, SiteResolution::VariantTags(tags));
            } else if payload == Ty::VOID {
                self.record_site(s.inst, site, SiteResolution::MissingProperty);
            }
            return Ok(payload);
        }
        let class = self.types.class_of(stripped);
        // `stack` is an accessor that only an error's dynamic view holds (`std_exception_stack`).
        if property == "stack" && self.native_error(stripped) {
            self.make_dynamic(stripped);
        }
        if let Some(ty) = self.member_type(s.inst, site, stripped, property, class)? {
            if ty != Ty::DYNAMIC
                && matches!(
                    self.read_record(s.inst, object, stripped, property),
                    Read::Supplied
                )
            {
                self.make_dynamic(stripped);
                self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                return Ok(Ty::DYNAMIC);
            }
            if !self.guards.is_empty()
                && !matches!(ty, Ty::DYNAMIC | Ty::BOTTOM | Ty::OPEN)
                && !self.calls_accessor(s.inst, site)
                && let Some(path) = crate::narrowing::path(site)
            {
                let narrowed = self.guarded_read(&path, ty);
                if narrowed != ty && narrowed != Ty::BOTTOM && !narrowed.is_nullish_or_never() {
                    self.narrow_read(s.inst, site, narrowed)?;
                    return Ok(narrowed);
                }
            }
            return Ok(ty);
        }
        if self.own_error_property(stripped, property) || self.native_properties(stripped) {
            self.make_dynamic(stripped);
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if matches!(
            self.read_record(s.inst, object, stripped, property),
            Read::Absent
        ) {
            self.record_site(s.inst, site, SiteResolution::MissingProperty);
            return Ok(Ty::VOID);
        }
        if stripped == Ty::OPEN || self.lacks_dynamic_form(stripped) {
            return Ok(Ty::OPEN);
        }
        self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
        Ok(Ty::DYNAMIC)
    }

    /// Rejects a member that the standard defines and the compiler does not implement, unless
    /// guest code may give the receiver one of that name.
    pub(super) fn check_standard_member(
        &mut self,
        reader: InstanceId,
        receiver: Ty,
        property: &str,
        byte_offset: u32,
    ) -> Result<()> {
        let homes = self.prototypes(self.types.kind(receiver));
        let missing = (homes.iter())
            .flat_map(|home| home.chain().iter().chain(&[Home::ObjectPrototype]))
            .find(|&&home| crate::engine::boundary::lacks(home, property));
        match missing {
            Some(home)
                if !self.may_be_object(receiver) || !self.protocol_write(reader, property) =>
            {
                Err(Diagnostic::unsupported(format!(
                    "{}.prototype.{property} is not supported yet",
                    home.name()
                ))
                .with_fallback_span(self.hir.locations.member_span(byte_offset)))
            }
            _ => Ok(()),
        }
    }

    pub(super) fn lacks_dynamic_form(&self, ty: Ty) -> bool {
        self.resource_owner(ty).is_some()
            || self
                .types
                .kind(ty)
                .native()
                .is_some_and(perry_mir::ValueKind::is_temporal)
    }

    /// Whether `property` of `receiver` is an own property of an `Error` object such as
    /// Node's `code`, kept in the property storage all dynamic views of the error share.
    pub(super) fn own_error_property(&mut self, receiver: Ty, property: &str) -> bool {
        self.error_write(receiver, Some(property))
            && builtins::property_type(self.types, receiver, property).is_none()
    }

    /// Whether a write of `property` (`None` for a computed key) to `receiver` goes to the
    /// property storage of an error, which its typed reads consult once a view exists.
    pub(super) fn error_write(&mut self, receiver: Ty, property: Option<&str>) -> bool {
        self.native_error(receiver) && !matches!(property, Some("payload" | "val"))
    }

    /// The alternatives that the guards leave, if they exclude any.
    fn guarded_alternatives(
        &mut self,
        path: &crate::narrowing::Path<'h>,
        receiver: Ty,
    ) -> Option<Vec<Ty>> {
        let guards = self.guards.properties(path);
        guards.clone().next()?;
        let mut kept = self.types.alternatives(receiver).to_vec();
        let arms = kept.len();
        kept.retain(|&arm| {
            !guards.clone().any(|(name, label, equal)| {
                builtins::property_type(self.types, arm, name)
                    .is_some_and(|ty| matches!(self.types.kind(ty), TyKind::Literal(tag) if (tag.get(self.ctx) == label) != equal))
            })
        });
        (kept.len() < arms).then_some(kept)
    }

    /// What the slots of `arms` hold under the name, if nothing else can supply the member.
    fn guarded_payload(
        &mut self,
        inst: InstanceId,
        object: &'h Expr,
        arms: &[Ty],
        property: &str,
    ) -> Option<Ty> {
        let mut payload = Ty::BOTTOM;
        for &arm in arms {
            let held = match self.read_record(inst, object, arm, property) {
                Read::Field(ty) => ty,
                Read::Absent if self.builtin_member(arm, property).is_none() => Ty::VOID,
                Read::Foreign => builtins::property_type(self.types, arm, property)?,
                Read::Absent | Read::Supplied => return None,
            };
            payload = self.types.join(payload, held);
        }
        (payload != Ty::BOTTOM).then_some(payload)
    }

    pub(super) fn dynamic_property_plan(
        &mut self,
        inst: InstanceId,
        site: &Expr,
        homes: Homes,
        property: &str,
    ) -> Result<()> {
        self.read_builtins_at(inst, homes, property);
        let functions = Homes::of(&[Home::FunctionPrototype]);
        let plan = if homes.intersects(functions)
            && let Some(template) = self.index.builtin_at(functions, property)
        {
            Some(self.boxed_arm(template.uncaptured(), inst)?)
        } else {
            None
        };
        self.record_site(inst, site, SiteResolution::DynamicMember(plan));
        Ok(())
    }

    fn read_record(
        &mut self,
        inst: InstanceId,
        object: &'h Expr,
        record: Ty,
        property: &str,
    ) -> Read {
        let name = self.types.intern_name(property);
        let probe = match self.types.read_field(record, name, false) {
            // A write under the name reaches the slot.
            Read::Field(ty) if self.types.may_be_undefined(ty) => {
                origins::Probe::Prototype(Property::Field(name))
            }
            Read::Absent => origins::Probe::Field(name),
            read => return read,
        };
        let added = self.has_property(inst, self.operand(object).origin, probe);
        self.types.read_field(record, name, added)
    }

    fn iterator_member(&mut self, inst: InstanceId, site: &'h Expr, property: &str) -> bool {
        // Delegation can request a missing method. Other methods need a visible write.
        self.index
            .method_template(&[Home::GeneratorPrototype], BuiltinKey::Name(property))
            .is_some()
            || hir_compat::member(site).is_some_and(|(object, _)| {
                let key = Property::Field(self.types.intern_name(property));
                self.has_property(
                    inst,
                    self.operand(object).origin,
                    origins::Probe::Method(key),
                )
            })
    }

    fn regexp_modified(&mut self, inst: InstanceId, property: &str) -> bool {
        self.protocol_write(inst, property)
            || self.protocol_write(inst, "__proto__")
            || property == "flags"
                && self.index.builtin_members.iter().any(|member| {
                    member.home == Home::RegExpPrototype
                        && matches!(member.key, BuiltinKey::Getter(key) if self.protocol_write(inst, key))
                })
    }

    pub(super) fn member_type(
        &mut self,
        inst: InstanceId,
        site: &'h Expr,
        stripped: Ty,
        property: &str,
        class: Option<ClassInstId>,
    ) -> Result<Option<Ty>> {
        let reflective_class = class.is_some_and(|id| self.reflective_instance(inst, id));
        let boxed = self.boxed_members(stripped)
            || reflective_class
            || self.types.kind(stripped).iterator_view().is_some()
                && self.iterator_member(inst, site, property);
        if stripped == Ty::OPEN || boxed {
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
        }
        let bytes_union = matches!(self.types.kind(stripped), TyKind::Union(span) if self.types.ty_slice(span).iter().any(|&member| self.types.kind(member) == TyKind::Native(Home::Uint8ArrayPrototype)));
        let constructor = self.types.alternatives(stripped).iter().any(|&a| {
            matches!(
                self.types.layout(a),
                Some(Layout::Function(Callee::Constructor(_)))
            )
        });
        let dynamic_receiver = constructor
            || self.regex_annotation(stripped)
                && self.regexp_modified(inst, property)
                && self
                    .member_function(stripped, BuiltinKey::Getter(property))?
                    .is_some()
            || !boxed
                && self.builtin_member(stripped, property).is_some()
                && hir_compat::member(site).is_some_and(|(object, _)| {
                    self.hides_builtin(inst, object, stripped, Some(property))
                });
        if stripped == Ty::DYNAMIC || dynamic_receiver {
            let homes = self.member_homes(stripped);
            self.dynamic_property_plan(inst, site, homes, property)?;
            if dynamic_receiver {
                self.make_dynamic(stripped);
            }
            return Ok(Some(Ty::DYNAMIC));
        } else if bytes_union
            && self
                .index
                .builtins_by_name
                .get(property)
                .is_some_and(|entries| {
                    entries
                        .iter()
                        .any(|entry| entry.primary && entry.key == BuiltinKey::Getter(property))
                })
        {
            // A byte view in a union reads its getters through the dispatcher.
            self.facts.reach(Homes::of(&[Home::TypedArrayPrototype]));
            self.read_builtins_at(inst, Homes::ALL, property);
            self.boxed_dispatcher();
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
        }
        if let Some(class) = class {
            let update =
                hir_compat::Reference::of(site).and_then(|reference| match reference.access {
                    hir_compat::Access::Update { strict, .. } => Some(strict),
                    _ => None,
                });
            if let Some(mut ty) = self.instance_field(class, property) {
                if ty == Ty::BOTTOM {
                    self.initialize_class(class, 0, Some(inst))?;
                    ty = self.instance_field(class, property).unwrap_or(ty);
                }
                if update.is_some() {
                    let written = self.numeric_result(ty);
                    self.write_field(self.class_insts[class].ty, Some(property), written);
                }
                if reflective_class {
                    self.make_dynamic(ty);
                    return Ok(Some(Ty::DYNAMIC));
                }
                return Ok(Some(ty));
            }
            let get = self.request_accessor(inst, class, property, None)?;
            let previous = get.map_or(Ty::VOID, |id| {
                self.read_slot(inst, self.instances[id].return_loc)
            });
            let set = if update.is_some() {
                let written = self.numeric_result(previous);
                self.request_accessor(inst, class, property, Some(written))?
            } else {
                None
            };
            let call = match (get, set) {
                (Some(get), Some(set)) => Some(MemberCall::Update { get, set }),
                (Some(get), None) => {
                    if update == Some(true) {
                        self.raise_type(Ty::BOXED_REASON);
                    }
                    Some(MemberCall::Get(get))
                }
                (None, Some(set)) => Some(MemberCall::Set(set)),
                (None, None) => None,
            };
            if let Some(call) = call {
                self.record_site(inst, site, SiteResolution::Accessor(call));
                return Ok(Some(previous));
            }
            let cid = self.class_insts[class].class;
            if property == "constructor" {
                self.facts.escape_constructor(self.index, cid);
            } else if self
                .index
                .prototype_member(cid, property, MemberKind::Method)
                .is_some()
                || self.builtin_member(stripped, property).is_some()
            {
                self.make_dynamic(stripped);
                self.read_builtins_at(inst, Homes::ALL, property);
            }
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
            return Ok(Some(Ty::DYNAMIC));
        }
        if let Some(template) = self.member_function(stripped, BuiltinKey::Getter(property))? {
            let (target, ret) = self.request_call(
                InstanceReq::new(template, &[], Some(inst))
                    .receiver(Some(Receiver::Object(self.types.widened(stripped))))
                    .at(site.byte_offset().unwrap_or(0)),
            )?;
            self.record_site(
                inst,
                site,
                SiteResolution::Accessor(MemberCall::Get(target)),
            );
            return Ok(Some(ret));
        }
        let ty = builtins::property_type(self.types, stripped, property);
        if ty.is_none()
            && let Some(homes) = self.builtin_member(stripped, property)
        {
            self.facts.reach(homes);
            self.read_builtins_at(inst, homes, property);
            let plan = match self.types.common(stripped, |kind| {
                self.index
                    .method_template(self.prototypes(kind), BuiltinKey::Name(property))
            }) {
                Some(template) => Some(self.boxed_arm(template.uncaptured(), inst)?),
                None => None,
            };
            self.record_site(inst, site, SiteResolution::DynamicMember(plan));
            return Ok(Some(Ty::DYNAMIC));
        }
        if ty.is_none() && matches!(self.types.kind(stripped), TyKind::Union(_)) {
            if !boxed {
                self.make_dynamic(stripped);
            }
            let homes = self.member_homes(stripped);
            self.dynamic_property_plan(inst, site, homes, property)?;
            return Ok(Some(Ty::DYNAMIC));
        }
        Ok(ty.or_else(|| boxed.then_some(Ty::DYNAMIC)))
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

    fn eval_delete(
        &mut self,
        s: &mut EvalState,
        obj_ty: Ty,
        key: hir_compat::MemberKey<'h>,
    ) -> Result<Ty> {
        let ty = self.eval_key(s, key)?;
        if self.is_boxed(obj_ty) {
            self.record_key(s.inst, obj_ty, (key, ty), MemberRead::Integrity);
        }
        self.note_protocol_write(s.inst, key.expression(), ty);
        // A delete from an error removes an own property of its dynamic view.
        if self.types.alternatives(obj_ty).iter().any(|&a| {
            matches!(
                self.types.layout(a),
                Some(Layout::Function(Callee::Constructor(_)) | Layout::Instance { .. })
            ) || self.native_error(a)
        }) {
            self.make_dynamic(obj_ty);
        }
        if self.is_boxed(obj_ty) || self.empty_record(obj_ty) {
            self.note_dynamic_mutation(s.inst);
        }
        self.note_element_write(obj_ty);
        Ok(Ty::BOOLEAN)
    }

    /// The operands of the intrinsic `op` that `expr` lowers to, in order, and what it observes.
    pub(super) fn eval_intrinsic(
        &mut self,
        s: &mut EvalState,
        op: perry_mir::Intrinsic,
        inputs: impl Iterator<Item = builtins::IntrinsicInput<'h>>,
    ) -> Result<()> {
        use builtins::IntrinsicInput::*;
        use perry_mir::Intrinsic::*;
        if matches!(op, JsonDefineProperty | JsonReflectDefineProperty) {
            self.boxed_dispatcher();
            self.raise_type(Ty::BOXED_REASON);
        }
        let inputs: Vec<_> = inputs.collect();
        // A keyed operation accesses the member of its target that its second operand names.
        let key = match inputs.get(1) {
            Some(&Dynamic(Some(key)))
                if matches!(
                    op,
                    JsonDescriptor
                        | JsonHasProperty
                        | JsonDefineProperty
                        | JsonReflectDefineProperty
                        | JsonReflectDelete
                ) =>
            {
                Some(hir_compat::MemberKey::computed(key, 0))
            }
            _ => None,
        };
        let mut operands = Vec::new();
        for (position, input) in inputs.into_iter().enumerate() {
            match input {
                Dynamic(Some(operand)) => {
                    let ty = match key {
                        Some(key)
                            if position == 0
                                && hir_compat::global_name(operand) == Some("globalThis") =>
                        {
                            self.eval_object(s, operand, key)?
                        }
                        _ => self.eval_coerced(s, operand, Ty::DYNAMIC)?,
                    };
                    operands.push((operand, ty));
                }
                // ToNumber and ToString call an object's methods through ToPrimitive.
                Length(Some(e)) | CoerceNumber(e) | Display(e) | ErrorMessage(Some(e)) => {
                    let ty = self.eval_expr(s, e)?;
                    self.convert_to_primitive(s.inst, ty)?;
                }
                Required(e, ..) => {
                    self.eval_expr(s, e)?;
                }
                Literal(_) | Dynamic(None) | Length(None) | ErrorMessage(None) => {}
            }
        }
        self.observe_reflectively(s.inst, op, Some(&operands))
    }

    pub(super) fn instance_field(&self, class: ClassInstId, name: &str) -> Option<Ty> {
        self.types.instance_field(self.class_insts[class].ty, name)
    }

    pub(super) fn object_props_of(&mut self, stripped: Ty) -> Option<Vec<ObjectProp>> {
        let props = match self.types.layout(stripped) {
            Some(Layout::Record(props)) => props,
            Some(Layout::Dictionary(_)) => return Some(Vec::new()),
            _ => return None,
        };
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
        s: &mut EvalState,
        expr: &'h Expr,
        parts: &'h [perry_hir::ir::ObjectPart],
        expected: Option<Ty>,
    ) -> Result<Ty> {
        if parts
            .iter()
            .any(|part| part.defines_key() && hir_compat::static_property(part).is_none())
        {
            self.reflective_call(s.inst, Runtime::ToPrimitive, None)?;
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
                self.share_slot(val_ty);
                let norm = self.types.normalize_for_storage(val_ty);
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
                let (stripped, nullish) = self.types.strip_nullish(val_ty);
                self.box_own_properties(stripped);
                if let Some(Layout::Dictionary(_)) = self.types.layout(stripped) {
                    is_dynamic = true;
                    continue;
                }
                let Some(fields) = self.copy_shape(s.inst, val_expr, stripped) else {
                    is_dynamic |= self.may_be_object(stripped)
                        || self
                            .types
                            .alternatives(stripped)
                            .iter()
                            .any(|&ty| self.types.widened(ty) == Ty::STRING);
                    continue;
                };
                for field in fields {
                    let at = props.iter().position(|p| p.name == field.name);
                    let earlier = at.map(|at| props[at]);
                    let field = (self.types).copied_field(earlier, field, nullish.is_some());
                    match at {
                        Some(at) => props[at] = field,
                        None => props.push(field),
                    }
                }
            }
        }
        if has_bottom {
            Ok(Ty::BOTTOM)
        } else if is_dynamic {
            Ok(Ty::DYNAMIC)
        } else {
            self.closed_object(s.inst, expr, props, expected)
        }
    }
}
