//! Property access, class fields, object spreads, collections, and function comparisons.
use super::*;
use crate::{engine::types::LocalStorage, narrowing::Discriminant};

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn eval_children(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        evaluated: Option<&Expr>,
    ) -> Result<bool> {
        self.eval_children_boxing(s, expr, evaluated, &[])
    }

    /// [Self::eval_children], where the children in `boxed` are operands that generated code
    /// converts with ToPrimitive or passes to dynamic code, which can call their methods.
    /// Returns whether a child may be an object whose conversion calls its methods.
    pub(super) fn eval_children_boxing(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        evaluated: Option<&Expr>,
        boxed: &[&Expr],
    ) -> Result<bool> {
        let mut result = Ok(false);
        perry_hir::walker::walk_expr_children(expr, &mut |child| {
            if let Ok(may_hook) = &mut result
                && !evaluated.is_some_and(|e| std::ptr::eq(e, child))
            {
                match self.eval_expr(s, child) {
                    Ok(ty) => {
                        if boxed.iter().any(|&operand| std::ptr::eq(operand, child)) {
                            self.make_dynamic(ty);
                        }
                        *may_hook |= self.may_be_object(ty);
                    }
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

    fn guarded_read(
        &mut self,
        s: &EvalState<'h>,
        path: &crate::narrowing::Path<'h>,
        mut ty: Ty,
    ) -> Ty {
        if let Some(excluded) = s.guards.excluded(path) {
            ty = self.types.exclude_absences(ty, excluded);
        }
        self.narrow_typeof(ty, s.guards.tags(path, Discriminant::TypeOf))
    }

    fn narrow_read(&mut self, inst: InstanceId, expr: &Expr, narrowed: Ty) -> Result<()> {
        let present = self.types.strip_nullish(narrowed).0;
        if !matches!(
            self.types.kind(present),
            TyKind::Void | TyKind::Bottom | TyKind::Never | TyKind::Union(_)
        ) {
            self.site_mut(inst, expr)?.narrowed = Some(narrowed);
        }
        Ok(())
    }

    pub(super) fn eval_local_get(
        &mut self,
        s: &mut EvalState<'h>,
        id: LocalId,
        read: Option<&Expr>,
    ) -> Result<Ty> {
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
        if ty == Ty::BOTTOM
            && local.flags.contains(LocalFlags::DEFERRED)
            && let Some(loc) = self.local_location(s.inst, lidx)
            && !self.facts.pending_assignments.contains(loc.index())
        {
            if local.flags.contains(LocalFlags::INFERRED_DEFERRED)
                && !local.flags.intersects(LocalFlags::WRITTEN)
            {
                self.write_local_value(s, lidx, Ty::VOID)?;
            }
            return Ok(Ty::VOID);
        }
        if local.flags.contains(LocalFlags::INFERRED_DEFERRED)
            && ty != Ty::BOTTOM
            && !s.guards.initialized(id)
            && !self.types.may_reference(ty)
        {
            self.write_local_value(s, lidx, Ty::VOID)?;
            ty = self.types.with_absences(ty, Absence::Undefined);
        }
        if s.guards.depth() != 0 {
            let stored = ty;
            let path = crate::narrowing::Path::local(id);
            ty = self.guarded_read(s, &path, ty);
            let classes = s.guards.tags(&path, Discriminant::InstanceOf);
            ty = self.narrow_instance_test(s.inst, ty, classes);
            if let Some(truth) = s.guards.array(&path) {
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

    fn static_field_loc(&self, site: &Expr) -> Option<LocId> {
        match self.index.locals.rows[self.index.expressions.static_field(site)?].storage {
            LocalStorage::Module(loc) => Some(loc),
            LocalStorage::Activation(_) => None,
        }
    }

    pub(super) fn read_static_field(&mut self, reader: InstanceId, site: &Expr) -> Ty {
        self.static_field_loc(site)
            .map_or(Ty::OPEN, |loc| self.read_loc(loc, reader))
    }

    /// `site`, a write of `value` to a static field. A field whose annotation names its type
    /// keeps that type, which the value converts to, as a declared binding's does; functions
    /// decide the type of one whose annotation admits them.
    pub(super) fn write_static_field(
        &mut self,
        s: &mut EvalState<'h>,
        site: &'h Expr,
        value: &'h Expr,
    ) -> Result<Ty> {
        let val_ty = self.eval_expr(s, value)?;
        let Some(loc) = self.static_field_loc(site) else {
            return Ok(val_ty);
        };
        let declared = (self.index.expressions.static_field(site))
            .map_or(Ty::OPEN, |local| self.index.locals.rows[local].declared);
        if !self.types.fixes_layout(declared) {
            let norm = self
                .types
                .normalize_for_storage(self.ctx, self.decls, val_ty);
            self.write_loc(loc, norm);
        } else {
            self.record_coercion(s.inst, value, val_ty, declared);
        }
        Ok(val_ty)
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
        let source = input.map(|ty| {
            let present = self.types.strip_nullish(ty).0;
            self.resolve_cell_read(s.inst, present)
        });
        if source == Some(Ty::BOTTOM) {
            return Ok(Ty::BOTTOM);
        }
        let mut parameters = [Ty::DYNAMIC; 2];
        if let (Some(source), Some(operand)) = (source, init) {
            if is_map {
                if let Some(Expr::Array(entries, _)) = init
                    && let Some(Expr::Array(pair, _)) = entries.first()
                    && let [key, value] = pair.as_slice()
                {
                    parameters = [self.eval_expr(s, key)?, self.eval_expr(s, value)?];
                } else if let Some(elem) = self.iterated_element_of(s.inst, source, operand)? {
                    match self.types.kind(elem) {
                        TyKind::Array(value) => parameters.fill(value),
                        TyKind::Tuple(span) if let [key, value] = self.types.ty_slice(span) => {
                            parameters = [*key, *value]
                        }
                        _ => {}
                    }
                }
            } else if let Some(elem) = self.iterated_element_of(s.inst, source, operand)? {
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

    pub(super) fn boxed_members(&mut self, ty: Ty) -> bool {
        use crate::shapes::generics::{Resolver, UnionFamily};
        let ty = if matches!(self.types.kind(ty), TyKind::Named(_)) {
            Resolver::new(self.ctx, self.decls, self.types)
                .structure(ty)
                .unwrap_or(ty)
        } else {
            ty
        };
        match self.types.kind(ty) {
            TyKind::Dynamic | TyKind::Symbol | TyKind::ClassConstructor(_) => true,
            TyKind::Generic { .. }
                if builtins::generator(self.ctx, self.decls, self.types, ty).is_some() =>
            {
                true
            }
            TyKind::ClassInst(id) => self.class_insts[id].prototype.is_some(),
            TyKind::Union(span) => {
                let members = self.types.ty_slice(span).to_vec();
                Resolver::new(self.ctx, self.decls, self.types).union_family(&members)
                    == UnionFamily::Boxed
                    || members.iter().any(|&m| self.boxed_members(m))
                    || members.iter().all(|&m| {
                        self.types.instance_test(self.ctx, m, "Array") == Some(true)
                            || self.types.kind(m).nominal().is_some_and(|(name, _)| {
                                self.decls.unshadowed(name)
                                    && crate::source::CollectionKind::from_type_name(
                                        name.get(self.ctx),
                                    )
                                    .is_some()
                            })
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

    /// What a member expression reads from `ty`: a dictionary, then read, gives its values.
    pub(super) fn read_dict(&mut self, inst: InstanceId, ty: Ty) -> Ty {
        let present = self.types.strip_nullish(ty).0;
        let TyKind::Cell {
            loc,
            kind: CellKind::Dict,
        } = self.types.kind(present)
        else {
            return ty;
        };
        if self.dict_reads.insert(loc.index()) {
            self.facts.mark(Fact::Storage(loc));
        }
        self.resolve_cell_read(inst, ty)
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
        let mut first = None;
        let mut mixed = false;
        let mut scalar = true;
        let fields = self
            .types
            .object_slice(props)
            .iter()
            .map(|p| p.ty)
            .collect::<Vec<_>>();
        for field in fields {
            let (inner, _) = self.types.strip_nullish(field);
            let ty = self.types.widened(inner);
            scalar &= self.types.kind(ty).scalar().is_some();
            mixed |= *first.get_or_insert(ty) != ty;
        }
        mixed && !scalar
    }

    pub(super) fn eval_key(&mut self, s: &mut EvalState<'h>, index: &'h Expr) -> Result<Ty> {
        let ty = self.eval_expr(s, index)?;
        self.convert_to_primitive(s.inst, ty)?;
        Ok(match index {
            Expr::String(name) => self.types.literal(self.ctx, name),
            _ => ty,
        })
    }

    pub(super) fn builtin_member(&self, receiver: Ty, property: &str) -> Option<Homes> {
        let homes = self.direct_homes(self.types.kind(receiver));
        (homes != Homes::default()
            && self.index.builtins().any(|id| {
                matches!(self.index.view(id).kind, TemplateKind::Builtin(b)
                    if b.homes().intersects(homes) && b.matches(&|key| key.named(property)))
            }))
        .then_some(homes)
    }

    pub(super) fn indexed_object(&self, receiver: Ty) -> bool {
        let kind = self.types.kind(receiver);
        kind.is_array() || builtins::typed_array(self.ctx, self.decls, kind).is_some()
    }

    pub(super) fn dynamic_index(&self, receiver: Ty, index: &Expr, key: Ty) -> bool {
        self.indexed_object(receiver)
            && key != Ty::BOTTOM
            && hir_compat::tuple_position(index).is_none()
            && (matches!(index, Expr::Number(_) | Expr::Integer(_))
                || self.types.kind(key).scalar() != Some(perry_mir::ValueKind::Number))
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
        let idx_ty = self.eval_key(s, index)?;
        if idx_ty == Ty::NEVER {
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::NEVER);
        }
        if idx_ty == Ty::BOTTOM {
            return Ok(Ty::BOTTOM);
        }
        if let TyKind::Cell { loc, kind } = self.types.kind(obj_def) {
            if kind == CellKind::Dict && self.dict_reads.insert(loc.index()) {
                self.facts.mark(Fact::Storage(loc));
            }
            if !kind.is_array() && !self.indexed_cell(kind, Some(idx_ty)) {
                self.write_loc(loc, Ty::OPEN);
            }
        }
        let obj_ty = self.resolve_cell_read(s.inst, obj_ty);
        if matches!(obj_ty, Ty::BOTTOM | Ty::NEVER) {
            return Ok(obj_ty);
        }
        if let Expr::String(name) = index {
            let stripped = self.types.strip_nullish(obj_ty).0;
            let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
            if let Some(ty) = self.member_type(s.inst, site, stripped, name, class)? {
                return Ok(ty);
            }
        }
        let receiver = self.types.strip_nullish(obj_ty).0;
        let position = hir_compat::tuple_position(index);
        let indexed = builtins::index_type(self.ctx, self.decls, self.types, obj_ty, position);
        if self.dynamic_index(receiver, index, idx_ty)
            || self.native_error(receiver)
            || self.types.has_func(receiver)
            || indexed.is_none() && !self.may_be_object(receiver)
            || idx_ty == Ty::SYMBOL
            || matches!(index, Expr::WellKnownSymbol(_))
            || receiver == self.types.named(self.ctx, "DataView")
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
        let boxed = self.boxed_members(receiver);
        if boxed || is_class {
            if self.is_index(idx_ty) {
                self.record_numeric_class_reads(s.inst, BuiltinRead::Exact);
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
        if boxed
            || receiver == Ty::OPEN && self.dict_cell(obj_def)
            || self.empty_record(receiver)
            || is_class
        {
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
        }
        if let TyKind::Array(element) = self.types.kind(receiver)
            && self.is_index(idx_ty)
            && s.present_element
                .is_some_and(|read| std::ptr::eq(read, site))
        {
            return Ok(element);
        }
        if position.is_none() && self.dynamic_record_read(receiver) {
            if let Some(fields) = indexed {
                self.make_dynamic(fields);
            }
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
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
        s: &mut EvalState<'h>,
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
                self.facts.flags.homes.insert(Homes::instance(class));
                return Ok(Ty::DYNAMIC);
            }
            if matches!(object, Expr::ClassRef(_))
                && self.index.expressions.static_field(object).is_some()
            {
                return Ok(self.read_static_field(s.inst, object));
            }
            if matches!(object, Expr::ClassRef(_)) {
                self.note_function_meta_name(property);
                let constructor = self.eval_expr(s, object)?;
                self.make_dynamic(constructor);
                let homes = self.member_homes(constructor);
                self.read_builtins_at(s.inst, homes, property);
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
            Assign(value) => return self.eval_member_assignment(s, site, receiver, key, value),
            Delete => return self.eval_delete(s, object, receiver, key),
            Read | Update { .. } => {}
        }
        let previous = match key {
            Named(name, offset) => self.read_property(s, site, object, receiver, name, offset)?,
            Computed(index, offset) => {
                if let Expr::LocalGet(id) = object
                    && self.index.locals.row(*id).is_some_and(|r| {
                        matches!(r.iteration, Some(hir_compat::Binding::Temporary))
                    })
                {
                    let resolved = self.resolve_cell_read(s.inst, receiver);
                    self.iterated_element_of(s.inst, resolved, object)?;
                }
                self.eval_index(s, site, receiver, index, offset)?
            }
        };
        if !matches!(access, Update { .. }) {
            return Ok(previous);
        }
        self.convert_to_primitive(s.inst, previous)?;
        let updated = self.numeric_result(previous);
        let receiver = self.types.strip_nullish(receiver).0;
        let key_type = match key {
            Named(name, _) => self.types.literal(self.ctx, name),
            Computed(index, _) => self.operand(index).ty,
        };
        self.write_member(s.inst, receiver, key_type, updated)?;
        Ok(updated)
    }

    fn read_property(
        &mut self,
        s: &mut EvalState<'h>,
        site: &'h Expr,
        object: &'h Expr,
        mut obj_ty: Ty,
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
        obj_ty = self.read_dict(s.inst, obj_ty);
        let stripped = self.types.strip_nullish(obj_ty).0;
        if let Some(path) = crate::narrowing::path(object)
            && let Some(payload) = self.guarded_property(s, &path, stripped, property)
        {
            if property == "val" {
                self.site_mut(s.inst, site)?.narrowed = Some(payload);
            }
            return Ok(payload);
        }
        let class = self.resolve_class_inst(s.inst, stripped, byte_offset)?;
        // `stack` is an accessor that only an error's dynamic view holds (`std_exception_stack`).
        if property == "stack" && self.native_error(stripped) {
            self.make_dynamic(stripped);
        }
        if let Some(ty) = self.member_type(s.inst, site, stripped, property, class)? {
            if class.is_none()
                && s.guards.depth() != 0
                && !matches!(ty, Ty::DYNAMIC | Ty::BOTTOM | Ty::OPEN)
                && let Some(path) = crate::narrowing::path(site)
            {
                let narrowed = self.guarded_read(s, &path, ty);
                if narrowed != ty
                    && !matches!(narrowed, Ty::BOTTOM | Ty::NEVER | Ty::VOID | Ty::NULL)
                {
                    self.narrow_read(s.inst, site, narrowed)?;
                    return Ok(narrowed);
                }
            }
            return Ok(ty);
        }
        if let Some(receiver_homes) = self.builtin_member(stripped, property) {
            self.facts.flags.homes.insert(receiver_homes);
            self.read_builtins(s.inst, |key| key.named(property));
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if self.own_error_property(stripped, property) || self.indexed_object(stripped) {
            self.make_dynamic(stripped);
            self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            return Ok(Ty::DYNAMIC);
        }
        if self.types.closed_record(stripped).is_some() {
            let key = Selector::Field(self.types.intern_name(property));
            if self.has_projection(s.inst, self.operand(object).origin, key)
                || matches!(object, Expr::LocalGet(id) if self.index.locals.row(*id).is_some_and(|r| r.flags.contains(LocalFlags::PARAM)))
            {
                self.record_site(s.inst, site, SiteResolution::DynamicMember(None));
            } else if self.hir.locations.is_pattern_key(byte_offset) {
                return Ok(Ty::VOID);
            }
            return Ok(Ty::DYNAMIC);
        }
        Ok(Ty::OPEN)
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
        s: &EvalState<'h>,
        path: &crate::narrowing::Path<'h>,
        receiver: Ty,
        property: &str,
    ) -> Option<Ty> {
        let guards = s.guards.properties(path);
        guards.clone().next()?;
        let shape = crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
            .structure(receiver)?;
        let TyKind::Union(arms) = self.types.kind(shape) else {
            return None;
        };
        let mut result = Ty::BOTTOM;
        let mut excluded = false;
        for id in self.types.items(arms) {
            let arm = self.types[id];
            if guards.clone().any(|(name, label, equal)| {
                builtins::property_type(self.ctx, self.decls, self.types, arm, name)
                    .is_some_and(|ty| matches!(self.types.kind(ty), TyKind::Literal(tag) if (tag.get(self.ctx) == label) != equal))
            }) {
                excluded = true;
            } else {
                let ty = builtins::property_type(self.ctx, self.decls, self.types, arm, property)
                    .unwrap_or(Ty::VOID);
                result = self.types.join(result, ty);
            }
        }
        (excluded && result != Ty::BOTTOM).then_some(result)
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
            let homes = self.member_homes(stripped);
            self.read_builtins_at(inst, homes, property);
        } else if bytes_union
            && self.index.builtins().any(|template| {
                matches!(self.index.view(template).kind, TemplateKind::Builtin(b) if matches!(b.key, BuiltinKey::Getter(name) if name == property))
            })
        {
            // A byte view in a union reads its getters through the dispatcher.
            self.facts.flags.homes.insert(Homes::of(&[Home::TypedArrayPrototype]));
            self.read_builtins(inst, |key| key.named(property));
            let dispatch = self.boxed_dispatcher();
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
            let update =
                hir_compat::Reference::of(site).and_then(|reference| match reference.access {
                    hir_compat::Access::Update { strict, .. } => Some(strict),
                    _ => None,
                });
            if let Some(loc) = self.class_field_loc(class, property) {
                let ty = self.read_loc(loc, inst);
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
                self.read_loc(self.instances[id].return_loc, inst)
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

    /// `key in object` and `Object.hasOwn(object, key)` observe whether a built-in function is
    /// installed on what `object` reaches, so they read the name as a property read does.
    pub(super) fn eval_presence(
        &mut self,
        s: &mut EvalState<'h>,
        object: &'h Expr,
        key: &'h Expr,
    ) -> Result<Ty> {
        let object = self.eval_object(s, object, hir_compat::MemberKey::Computed(key, 0))?;
        self.reach_homes(object);
        let key_ty = self.eval_expr(s, key)?;
        self.convert_to_primitive(s.inst, key_ty)?;
        self.read_key(s.inst, key, key_ty);
        Ok(Ty::BOOLEAN)
    }

    fn eval_delete(
        &mut self,
        s: &mut EvalState<'h>,
        object: &'h Expr,
        obj_ty: Ty,
        key: hir_compat::MemberKey<'h>,
    ) -> Result<Ty> {
        // A dynamic receiver may be a frozen built-in prototype, whose delete throws only if
        // the member is present.
        if let hir_compat::MemberKey::Named(name, _) = key
            && obj_ty == Ty::DYNAMIC
        {
            self.read_builtins(s.inst, |builtin| builtin.named(name));
        }
        if let hir_compat::MemberKey::Computed(index, _) = key {
            let idx_ty = self.eval_key(s, index)?;
            if obj_ty == Ty::DYNAMIC {
                self.read_key(s.inst, index, idx_ty);
            }
            self.note_symbol_key(s.inst, obj_ty, Some(index), idx_ty);
        }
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
        self.define_member(s.inst, object, key, Value::scalar(Ty::VOID));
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
        use builtins::IntrinsicInput::*;
        use perry_mir::Intrinsic::*;
        if matches!(op, JsonDefineProperty | JsonReflectDefineProperty) {
            let target = self.boxed_dispatcher();
            self.record_site(s.inst, expr, SiteResolution::DynamicMember(Some(target)));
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
                Number(e)
                | Length(Some(e))
                | CoerceNumber(e)
                | Display(e)
                | ErrorMessage(Some(e)) => {
                    let ty = self.eval_expr(s, e)?;
                    self.convert_to_primitive(s.inst, ty)?;
                }
                Required(e, ..) => {
                    self.eval_expr(s, e)?;
                }
                Literal(_) | Dynamic(None) | Length(None) | ErrorMessage(None) => {}
            }
        }
        if let (Some(key), [(object, _), _, rest @ ..]) = (key, operands.as_slice()) {
            let stored = match (op, rest) {
                (JsonReflectDelete, _) => Some(Value::scalar(Ty::VOID)),
                (JsonDefineProperty | JsonReflectDefineProperty, [(descriptor, ty)]) => {
                    builtins::property_type(self.ctx, self.decls, self.types, *ty, "value").map(
                        |ty| {
                            let field = Selector::Field(self.types.intern_name("value"));
                            let origin =
                                self.project(s.inst, expr, self.operand(descriptor).origin, field);
                            Value { ty, origin }
                        },
                    )
                }
                _ => None,
            };
            if let Some(value) = stored {
                self.define_member(s.inst, object, key, value);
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
                if resolver.dictionary(stripped).is_some() {
                    is_dynamic = true;
                    continue;
                }
                let Some(fields) = self.object_props_of(stripped) else {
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
            Ok(self.closed_object(props))
        }
    }
}
