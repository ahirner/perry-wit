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
        let Some(class) = self.resolve_class_inst(s.inst, receiver, 0)? else {
            // A primitive converts as it is, and a built-in object through its `toString`.
            // ToString reads another object's `toString` and `valueOf` as a dynamic value's
            // properties, so its function fields are boxed for generated code to call.
            if let Some(target) = self.primitive_member(s.inst, ty, "string")? {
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
            self.record_site(
                s.inst,
                expr,
                SiteResolution::Accessor(MemberCall::Get(target)),
            );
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
            return Ok(self.facts.read_storage(s.inst, loc).1);
        }
        let Some(mut ty) = self.read_local_value(s.inst, lidx) else {
            return Ok(local.declared);
        };
        if local.starts_undefined() && !self.guards.was_assigned(id) {
            if ty == Ty::BOTTOM {
                return Ok(Ty::VOID);
            }
            if local.infers_assignments() {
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
        let declared = if !constructor.types.is_empty() {
            let declared = self.index.expressions.annotation(expr)?;
            let bound = self
                .index
                .substitute(self.types, declared, &self.type_bindings[s.inst]);
            Some(self.instantiate_annotated_class(bound, 0, Some(s.inst))?)
        } else {
            expected.map(|ty| self.types.strip_nullish(ty).0).filter(|&ty| {
                constructor.args.is_empty()
                    && matches!(self.types.kind(ty), TyKind::Generic { base, .. } if base.get(self.ctx) == constructor.name)
                    && !self.types.is_open(ty)
            })
        };
        let mut input = None;
        let mut parameters = [Ty::DYNAMIC; 2];
        if let Some((init, extra)) = constructor.args.split_first() {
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
            let source = self.resolve_cell_read(s.inst, value);
            if source == Ty::BOTTOM {
                return Ok(Ty::BOTTOM);
            }
            if declared.is_none()
                && let Some(elem) = self.iterated_item(source)
            {
                match (kind, self.types.kind(elem)) {
                    (Set, _) => parameters[0] = self.element_read(s.inst, init, source, elem),
                    (Map, TyKind::Array(value)) => {
                        parameters.fill(self.types.with_absences(value, Absence::Undefined))
                    }
                    (Map, TyKind::Tuple(span)) if let [key, value] = self.types.ty_slice(span) => {
                        parameters = [*key, *value]
                    }
                    _ => {}
                }
            }
            input = Some(value);
        }
        if parameters.contains(&Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let mut stored = None;
        let ty = if let Some(ty) = declared {
            if !weak
                && let TyKind::Generic { base, args } = self.types.kind(ty)
                && let Some(entry) = kind.entry(self.types.ty_slice(args))
            {
                let entry = &entry.key_value()[..self.types.ty_slice(args).len()];
                stored = Some(self.entry_layout(base, entry));
            }
            ty
        } else if weak {
            self.types.named(self.ctx, constructor.name)
        } else {
            let base = shapes::TypeName::new(self.ctx, kind.name().into());
            let parameters = parameters.map(|t| {
                if self.types.has_func(t) {
                    self.make_dynamic(t);
                    Ty::DYNAMIC
                } else if t == Ty::OPEN {
                    Ty::DYNAMIC
                } else {
                    t
                }
            });
            self.types
                .generic(base, &parameters[..if kind == Map { 2 } else { 1 }])
        };
        let ty = if weak {
            ty
        } else {
            self.located(s.inst, expr, ty, stored.unwrap_or(ty))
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

    pub(super) fn boxed_members(&mut self, ty: Ty) -> bool {
        use crate::shapes::generics::{Resolver, UnionFamily};
        let ty = if matches!(self.types.kind(ty), TyKind::Named(_)) {
            self.shape_of(ty)
        } else {
            ty
        };
        let classes = &self.class_insts;
        let mut resolver = Resolver::new(self.ctx, self.decls, self.types);
        let reflective = |id: ClassInstId| classes[id].mode.reflective();
        let TyKind::Union(span) = resolver.types.kind(ty) else {
            return resolver.boxed_member(ty, reflective);
        };
        let members = resolver.types.ty_slice(span).to_vec();
        resolver.union_family(&members, reflective) == UnionFamily::Boxed
            || members.iter().all(|&m| {
                self.types.instance_test(self.ctx, m, "Array") == Some(true)
                    || self.collection_kind(m).is_some()
            })
    }

    pub(super) fn record_shape(&mut self, ty: Ty) -> Option<Ty> {
        let shape =
            shapes::generics::Resolver::new(self.ctx, self.decls, self.types).structure(ty)?;
        self.types.closed_record(shape).map(|_| shape)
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

    pub(super) fn member_receiver(&mut self, ty: Ty) -> Ty {
        if self.types.kind(ty).nominal().is_some()
            && let Some(array) =
                crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                    .structure(ty)
            && matches!(self.types.kind(array), TyKind::Array(_))
        {
            return array;
        }
        ty
    }

    pub(super) fn builtin_member(&mut self, receiver: Ty, property: &str) -> Option<Homes> {
        let mut homes = self.receiver_homes(receiver);
        homes.insert(Homes::of(&[Home::ObjectPrototype]));
        self.index.builtin_at(homes, property).map(|_| homes)
    }

    fn receiver_homes(&mut self, receiver: Ty) -> Homes {
        let mut homes = Homes::default();
        for ty in self.types.alternatives(&receiver).to_vec() {
            let ty = self.member_receiver(ty);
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
        origins::Probe::guarding(member, reached)
            .is_some_and(|probe| self.has_property(reader, self.operand(object).origin, probe))
    }

    pub(super) fn native_properties(&self, receiver: Ty) -> bool {
        use perry_mir::ValueKind::*;
        let kind = self.types.kind(receiver);
        kind.is_array()
            || self.iterable_record(kind).is_some()
            || kind.nominal().is_some_and(|(name, _)| {
                self.decls.unshadowed(name)
                    && matches!(
                        perry_mir::ValueKind::builtin(name.get(self.ctx)),
                        Some(k) if k.typed_array().is_some()
                            || matches!(k, Date | ByteBuffer | DataView | Url | WeakCollection | WeakRef)
                    )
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
        let obj_ty = self.resolve_cell_read(s.inst, obj_ty);
        if matches!(obj_ty, Ty::BOTTOM | Ty::NEVER) {
            return Ok(obj_ty);
        }
        if let TyKind::Literal(name) = self.types.kind(idx_ty) {
            let name = name.get(self.ctx);
            let name = name.as_str();
            let stripped = self.types.strip_nullish(obj_ty).0;
            let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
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
        let indexed = builtins::index_type(self.ctx, self.decls, self.types, receiver, position)
            .map(|declared| self.stored_field(s.inst, receiver, "", declared));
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
        let is_class = self.types.alternatives(&obj_def).iter().any(|&a| {
            matches!(
                self.types.kind(a),
                TyKind::ClassInst(_) | TyKind::ClassConstructor(_)
            )
        });
        let boxed = self.boxed_members(receiver);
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
        if let TyKind::Array(element) = self.types.kind(receiver)
            && self.is_index(idx_ty)
            && self.guards.presence(site).is_some()
        {
            return Ok(element);
        }
        if is_class {
            self.make_dynamic(obj_def);
            return Ok(Ty::DYNAMIC);
        }
        let result = indexed.unwrap_or(if boxed { Ty::DYNAMIC } else { Ty::OPEN });
        Ok(
            if position.is_some() && matches!(self.types.kind(receiver), TyKind::Tuple(_)) {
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
                if key.iterated() {
                    let resolved = self.resolve_cell_read(s.inst, receiver);
                    self.iteration_of(s.inst, resolved, object)?;
                }
                self.eval_index(s, site, object, receiver, index, offset)?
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
        if matches!(property, "payload" | "val")
            && (self.types.caught_reason(stripped).is_some()
                || stripped == self.types.named(self.ctx, "Error"))
        {
            return Err(Diagnostic::unsupported(format!(
                "property {property} is not supported on Error yet"
            ))
            .with_fallback_span(self.hir.locations.member_span(byte_offset)));
        }
        if let Some(path) = crate::narrowing::path(object)
            && let Some((payload, tags)) = self.guarded_property(s.inst, &path, stripped, property)
        {
            if property == "val" {
                self.site_mut(s.inst, site)?.narrowed = Some(payload);
                let tags = self.types.type_list(&tags);
                self.record_site(s.inst, site, SiteResolution::VariantTags(tags));
            }
            return Ok(payload);
        }
        let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
        // `stack` is an accessor that only an error's dynamic view holds (`std_exception_stack`).
        if property == "stack" && self.native_error(stripped) {
            self.make_dynamic(stripped);
        }
        if let Some(ty) = self.member_type(s.inst, site, stripped, property, class)? {
            if ty != Ty::DYNAMIC
                && self.types.may_be_undefined(ty)
                && self.record_shape(stripped).is_some()
                && self.may_inherit(s.inst, object, property)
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
        let homes = self.prototypes(self.types.kind(stripped));
        let missing = (homes.iter().flat_map(|home| home.chain()))
            .find(|&&home| crate::engine::boundary::lacks(home, property));
        if let Some(home) = missing
            && !self.protocol_write(s.inst, property)
        {
            return Err(Diagnostic::unsupported(format!(
                "{}.prototype.{property} is not supported yet",
                home.name()
            ))
            .with_fallback_span(self.hir.locations.member_span(byte_offset)));
        }
        if self.own_error_property(stripped, property) || self.native_properties(stripped) {
            self.make_dynamic(stripped);
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if self.record_shape(stripped).is_some() {
            if self.has_field(s.inst, object, property) {
                self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
                return Ok(Ty::DYNAMIC);
            }
            let permits_absence = match object {
                Expr::LocalGet(id) => self.index.locals.row(*id).is_some_and(|info| {
                    if info.declared_dynamic() || info.implicit_parameter() {
                        return true;
                    }
                    let declared = self.index.substitute(
                        self.types,
                        info.declared,
                        &self.type_bindings[s.inst],
                    );
                    shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                        .property(declared, property)
                        .is_some()
                }),
                _ => false,
            };
            if permits_absence || self.hir.locations.permits_missing_property(byte_offset) {
                self.record_site(s.inst, site, SiteResolution::MissingProperty);
                return Ok(Ty::VOID);
            }
            return Ok(Ty::DYNAMIC);
        }
        if stripped == Ty::OPEN || self.lacks_dynamic_form(stripped) {
            return Ok(Ty::OPEN);
        }
        self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
        Ok(Ty::DYNAMIC)
    }

    pub(super) fn lacks_dynamic_form(&self, ty: Ty) -> bool {
        self.resource_owner(ty).is_some()
            || builtins::native_kind(self.ctx, self.decls, self.types.kind(ty))
                .is_some_and(perry_mir::ValueKind::is_temporal)
    }

    /// Whether `property` of `receiver` is an own property of an `Error` object such as
    /// Node's `code`, kept in the property storage all dynamic views of the error share.
    pub(super) fn own_error_property(&mut self, receiver: Ty, property: &str) -> bool {
        self.error_write(receiver, Some(property))
            && builtins::property_type(self.ctx, self.decls, self.types, receiver, property)
                .is_none()
    }

    /// Whether a write of `property` (`None` for a computed key) to `receiver` goes to the
    /// property storage of an error, which its typed reads consult once a view exists.
    pub(super) fn error_write(&mut self, receiver: Ty, property: Option<&str>) -> bool {
        self.native_error(receiver) && !matches!(property, Some("payload" | "val"))
    }

    fn guarded_property(
        &mut self,
        reader: InstanceId,
        path: &crate::narrowing::Path<'h>,
        receiver: Ty,
        property: &str,
    ) -> Option<(Ty, Vec<Ty>)> {
        let guards = self.guards.properties(path);
        guards.clone().next()?;
        let mut kept = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
            .flatten(&[receiver], 0);
        let arms = kept.len();
        kept.retain(|&arm| {
            !guards.clone().any(|(name, label, equal)| {
                builtins::property_type(self.ctx, self.decls, self.types, arm, name)
                    .is_some_and(|ty| matches!(self.types.kind(ty), TyKind::Literal(tag) if (tag.get(self.ctx) == label) != equal))
            })
        });
        drop(guards);
        let mut tags = Vec::new();
        if property == "val" {
            for &arm in &kept {
                tags.push(
                    builtins::property_type(self.ctx, self.decls, self.types, arm, "tag")
                        .unwrap_or(Ty::OPEN),
                );
            }
        }
        let result = self.arms_field(reader, &kept, property);
        (kept.len() < arms && result != Ty::BOTTOM).then_some((result, tags))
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

    fn has_field(&mut self, inst: InstanceId, object: &'h Expr, property: &str) -> bool {
        let name = self.types.intern_name(property);
        self.has_property(
            inst,
            self.operand(object).origin,
            origins::Probe::Field(name),
        )
    }

    fn may_inherit(&mut self, inst: InstanceId, object: &'h Expr, property: &str) -> bool {
        let field = Property::Field(self.types.intern_name(property));
        let origin = self.operand(object).origin;
        self.has_property(inst, origin, origins::Probe::Prototype(field))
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
                && self.index.builtins_by_home[Home::RegExpPrototype as usize]
                    .iter()
                    .any(|m| matches!(m.key, BuiltinKey::Getter(k) if self.protocol_write(inst, k)))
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
            || self.types.kind(stripped).iterator_view(self.ctx).is_some()
                && self.iterator_member(inst, site, property);
        if stripped == Ty::OPEN || boxed {
            self.record_site(inst, site, SiteResolution::DynamicMember(None));
        }
        let bytes_union = matches!(self.types.kind(stripped), TyKind::Union(span) if self.types.ty_slice(span).iter().any(|&member| matches!(self.types.kind(member), TyKind::Named(name) if name.get(self.ctx) == "Uint8Array")));
        let constructor = self
            .types
            .alternatives(&stripped)
            .iter()
            .any(|&a| matches!(self.types.kind(a), TyKind::ClassConstructor(_)));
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
            if let Some(loc) = self.class_field_loc(class, property) {
                let ty = self.facts.read_storage(inst, loc).1;
                if update.is_some() {
                    let written = self.numeric_result(ty);
                    self.write_joined(inst, loc, written);
                }
                if reflective_class {
                    self.make_dynamic(ty);
                    return Ok(Some(Ty::DYNAMIC));
                }
                return Ok(Some(ty));
            }
            let get = self.request_accessor(inst, class, property, None)?;
            let previous = get.map_or(Ty::VOID, |id| {
                self.facts
                    .read_storage(inst, self.instances[id].return_loc)
                    .1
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
        let ty = builtins::property_type(self.ctx, self.decls, self.types, stripped, property);
        let ty = ty.map(|declared| self.stored_field(inst, stripped, property, declared));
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
        if obj_ty == Ty::DYNAMIC {
            self.record_key(s.inst, obj_ty, (key, ty), MemberRead::Integrity);
        }
        self.note_protocol_write(s.inst, key.expression(), ty);
        // A delete from an error removes an own property of its dynamic view.
        if self.types.alternatives(&obj_ty).iter().any(|&a| {
            matches!(
                self.types.kind(a),
                TyKind::ClassConstructor(_) | TyKind::ClassInst(_)
            ) || self.native_error(a)
        }) {
            self.make_dynamic(obj_ty);
        }
        if obj_ty == Ty::DYNAMIC || self.empty_record(obj_ty) {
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

    pub(super) fn class_field_loc(&self, cinst_id: ClassInstId, property: &str) -> Option<LocId> {
        let cinst = &self.class_insts[cinst_id];
        let f_idx = self
            .index
            .class(cinst.class)
            .fields
            .iter()
            .position(|(f, _)| f.name == property)?;
        cinst.field_locs.locations().nth(f_idx)
    }

    pub(super) fn object_props_of(&mut self, stripped: Ty) -> Option<Vec<ObjectProp>> {
        if let TyKind::Object { props, .. } = self.types.kind(stripped) {
            return Some(self.types.object_slice(props).to_vec());
        }
        let props = shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
            .record(stripped, 0)?;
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
                // Lowering boxes a spread source, and a boxed error is its dynamic view.
                if self.native_error(stripped) {
                    self.make_dynamic(stripped);
                } else {
                    self.box_own_methods(stripped);
                }
                let mut resolver =
                    crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types);
                if resolver.index_signature(stripped).is_some() {
                    is_dynamic = true;
                    continue;
                }
                let Some(fields) = self.copy_shape(s.inst, val_expr, stripped) else {
                    is_dynamic |= self.may_be_object(stripped)
                        || self
                            .types
                            .alternatives(&stripped)
                            .iter()
                            .any(|&ty| self.types.widened(ty) == Ty::STRING);
                    continue;
                };
                for sp in fields {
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
            Ok(self.closed_object(s.inst, expr, props, expected))
        }
    }
}
