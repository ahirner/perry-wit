//! Escaping closures, capture collapsing, function coercions, and error annotation.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn closure_identity(
        &mut self,
        owner: InstanceId,
        template: TemplateId,
    ) -> FuncIdentity {
        let captures = self.index.template_captures(template);
        let view = self.index.view(template);
        let receiver = self.instances[owner]
            .receiver
            .filter(|_| view.captures_this);
        let capture_owner = if captures.is_empty()
            && receiver.is_none()
            && self.type_bindings[owner].is_empty()
            && view.generator_environment().is_none()
            && self.index.captured_class(template).is_none()
            && !self.is_identified(template, owner)
        {
            CaptureOwner::None
        } else {
            let instance = &self.instances[owner];
            let owner_template = instance.template;
            let nested = self.collapsed_closures.contains(template.index())
                || self
                    .types
                    .contains_func_template(instance.args, template, None)
                || captures.iter().any(|&local| {
                    self.read_local_value(owner, local).is_some_and(|ty| {
                        self.types.contains_func_template(
                            ty,
                            template,
                            Some(CaptureOwner::Instance(owner)),
                        )
                    })
                });
            if nested {
                self.collapse_closure(template, owner_template);
                CaptureOwner::Template(owner_template, receiver)
            } else {
                CaptureOwner::Instance(owner)
            }
        };
        FuncIdentity {
            template,
            capture_owner,
        }
    }

    pub(super) fn collapse_closure(&mut self, tid: TemplateId, owner_tid: TemplateId) {
        if !self.collapsed_closures.insert(tid.index()) {
            return;
        }
        for &lidx in self.index.template_captures(tid) {
            let local = self.index.locals.rows[lidx];
            let cloc =
                *self.collapsed_locals[lidx].get_or_insert_with(|| self.facts.alloc(Ty::BOTTOM));
            for (id, inst) in self.instances.iter_enumerated() {
                if inst.template == local.owner
                    && !self.inst_superseded.contains(id.index())
                    && let Some(loc) =
                        CaptureOwner::Instance(id).location(&self.instances, local, Some(cloc))
                {
                    self.facts.write(self.types, cloc, self.facts[loc]);
                }
            }
        }
        let owners: Vec<InstanceId> = self
            .instances
            .iter_enumerated()
            .filter_map(|(id, inst)| {
                (!self.inst_superseded.contains(id.index()) && inst.template == owner_tid)
                    .then_some(id)
            })
            .collect();
        for id in owners {
            self.enqueue(id);
        }
    }

    pub(super) fn is_escaping_env(&mut self, tid: TemplateId, reader: InstanceId) -> bool {
        self.subscriptions.read(reader, Fact::Escape(tid));
        self.facts.escaping.contains(tid.index())
    }

    pub(super) fn is_identified(&mut self, template: TemplateId, reader: InstanceId) -> bool {
        self.subscriptions.read(reader, Fact::Identity(template));
        self.facts.identified.contains(template.index())
    }

    pub(super) fn escape_thrown(&mut self, thrown: Ty) {
        for i in 0..self.types.alternatives(&thrown).len() {
            let alternative = self.types.alternatives(&thrown)[i];
            self.facts.flags.throws_symbol |= matches!(
                self.types.kind(alternative),
                TyKind::Symbol | TyKind::Dynamic | TyKind::Open | TyKind::TypeVar(_)
            );
            if !self.native_error(alternative) {
                self.make_dynamic(alternative);
            }
        }
    }

    /// Give each evaluation of the closure `template` an environment that identifies it.
    pub(super) fn identify(&mut self, template: TemplateId) {
        if self.facts.identified.insert(template.index()) {
            self.facts.mark(Fact::Identity(template));
        }
    }

    fn track_function_escapes(&mut self, ty: Ty, reader: InstanceId) {
        for id in self.types.func_members(&ty) {
            self.subscriptions.read(reader, Fact::Escape(id.template));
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
            &self.facts.escaping,
        )
    }

    pub(super) fn mark_escaping_env(&mut self, ty: Ty) {
        for identity in self.types.func_members(&ty) {
            self.facts.escape(self.index, identity);
        }
    }

    pub(super) fn capture_at_call(
        &mut self,
        identity: FuncIdentity,
        caller: Option<InstanceId>,
        suspends: bool,
    ) {
        let owner = identity.capture_owner;
        if owner.is_some() && (suspends || owner.instance() != caller) {
            self.facts.escape(self.index, identity);
        }
    }

    pub(super) fn prototypes(&self, kind: TyKind) -> &'static [Home] {
        use perry_mir::ValueKind;
        match kind {
            kind if kind.is_promise() => &[Home::PromisePrototype],
            TyKind::Regex(_) => &[Home::RegExpPrototype],
            kind if kind.is_array() || matches!(kind, TyKind::Tuple(_)) => &[Home::ArrayPrototype],
            _ => match kind.scalar() {
                Some(ValueKind::String) => &[Home::StringPrototype],
                Some(ValueKind::Number) => &[Home::NumberPrototype],
                Some(ValueKind::BigInt) => &[Home::BigIntPrototype],
                _ => kind
                    .nominal()
                    .filter(|(name, _)| self.decls.unshadowed(*name))
                    .map_or(&[], |(name, _)| Home::prototype(name.get(self.ctx))),
            },
        }
    }

    pub(super) fn direct_homes(&self, kind: TyKind) -> Homes {
        // A caught value may be an error or any other thrown value.
        match kind {
            TyKind::Caught(_) => Homes::of(&[Home::ErrorPrototype]),
            _ => Homes::reachable(self.prototypes(kind)),
        }
    }

    /// Record the runtime protocols and boxing requirements of a type. Object
    /// exposure and later writes are tracked at their projected slots.
    pub(super) fn make_dynamic(&mut self, ty: Ty) {
        let mut pending = vec![ty];
        let reader = self.active_site.map(|(owner, _)| owner);
        let mut visited = Vec::new();
        let mut dated = false;
        while let Some(ty) = pending.pop() {
            for i in 0..self.types.alternatives(&ty).len() {
                let alternative = self.types.alternatives(&ty)[i];
                let kind = self.types.kind(alternative);
                let homes = self.direct_homes(kind);
                dated |= homes.intersects(Homes::of(&[Home::DatePrototype]));
                self.facts.flags.homes.insert(homes);
                let template = match kind {
                    // A dynamic read reaches every field, index value, element, tuple item and
                    // type argument.
                    TyKind::Caught(reason) => {
                        self.observe_exception(reason);
                        continue;
                    }
                    TyKind::Promise(value, reason) => {
                        self.observe_exception(reason);
                        pending.push(value);
                        continue;
                    }
                    kind if let Some((name, _)) = kind.nominal()
                        && let Some(class) = self.decls.symbol(name).and_then(|s| s.class_id()) =>
                    {
                        for (id, instance) in self.class_insts.iter_enumerated() {
                            if instance.class == class {
                                pending.push(self.types.class_inst(id));
                            }
                        }
                        self.index.class(class).identity_template()
                    }
                    TyKind::Object { .. }
                    | TyKind::Array(_)
                    | TyKind::Tuple(_)
                    | TyKind::Generic { .. } => {
                        if matches!(kind, TyKind::Object { .. }) {
                            self.mark_exception_observed(alternative);
                        }
                        if matches!(kind, TyKind::Array(_)) {
                            self.facts
                                .observe_dynamic_source(DynamicSource::DynamicArray);
                        }
                        pending.extend(self.types.children(kind));
                        continue;
                    }
                    TyKind::Cell { loc, kind } => {
                        if !visited.contains(&loc) {
                            visited.push(loc);
                            let (_, stored) =
                                self.subscriptions.read_storage(&self.facts, reader, loc);
                            if kind.is_promise() {
                                let rejected = self.rejection_location(loc);
                                let (_, reason) =
                                    self.subscriptions
                                        .read_storage(&self.facts, reader, rejected);
                                self.observe_exception(reason);
                            }
                            if kind.is_array() {
                                self.facts
                                    .observe_dynamic_source(DynamicSource::DynamicArray);
                            }
                            pending.push(stored);
                        }
                        continue;
                    }
                    TyKind::Func(identity) => {
                        self.facts.escape(self.index, identity);
                        Some(identity.template)
                    }
                    TyKind::ClassInst(id) => {
                        let instance = &self.class_insts[id];
                        let class = instance.class;
                        for field in instance.field_locs.locations() {
                            if !visited.contains(&field) {
                                visited.push(field);
                                let (_, stored) =
                                    self.subscriptions.read_storage(&self.facts, reader, field);
                                pending.push(stored);
                            }
                        }
                        if let Some(parent) = instance.parent {
                            pending.push(self.types.class_inst(parent));
                        }
                        if self.facts.reads_constructor && self.facts.flags.mutates_dynamic {
                            self.facts.escape_constructor(self.index, class);
                        }
                        self.index.class(class).identity_template()
                    }
                    TyKind::ClassConstructor(id) => {
                        self.facts.escape_constructor(self.index, id);
                        continue;
                    }
                    _ => continue,
                };
                self.facts.mark_dynamic(template);
            }
        }
        // A dynamic date converts to a string only through its `builtins.ts` `toString`.
        if dated {
            self.facts.observe_dynamic_source(DynamicSource::DateValue);
        }
    }

    /// Makes the functions that the fields of a plain object `ty` hold dynamic, so the object
    /// keeps them for reflection that lists its own properties. A class instance's methods live
    /// on its prototype, which own keys do not list.
    pub(super) fn box_own_methods(&mut self, ty: Ty) {
        for alternative in self.types.alternatives(&ty).to_vec() {
            let kind = self.types.kind(alternative);
            if matches!(kind, TyKind::Object { .. }) {
                let methods: Vec<Ty> = (self.types.children(kind))
                    .filter(|&field| self.types.has_func(field))
                    .collect();
                for method in methods {
                    self.make_dynamic(method);
                }
            }
        }
    }

    /// Records the objects whose built-in functions a value of type `ty` reaches through its
    /// prototype chain, leaving an object static: a key test reads none of its properties.
    /// Lowering boxes a function value, which needs its dispatcher arm.
    pub(super) fn reach_homes(&mut self, ty: Ty) {
        for alternative in self.types.alternatives(&ty).to_vec() {
            let kind = self.types.kind(alternative);
            self.facts.flags.homes.insert(self.direct_homes(kind));
            match kind {
                TyKind::Func(_) | TyKind::ClassConstructor(_) => self.make_dynamic(alternative),
                TyKind::ClassInst(id) => {
                    if let Some(parent) = self.class_insts[id].parent {
                        self.reach_homes(self.class_insts[parent].ty);
                    }
                }
                _ => {}
            }
        }
    }

    /// The object of a member access under `key`. The global object there does not escape: it
    /// reaches the homes of the global bindings that the key names, as a read of each binding
    /// does, and every home only under a key that may name any.
    pub(super) fn eval_object(
        &mut self,
        s: &mut EvalState<'h>,
        object: &'h Expr,
        key: hir_compat::MemberKey<'h>,
    ) -> Result<Ty> {
        if hir_compat::global_name(object) != Some("globalThis") {
            let value = self.eval_expr(s, object)?;
            if let Some(key) = key.name()
                && !matches!(object, Expr::PrivateGuard { .. })
                && self.types.alternatives(&value).iter().any(|&ty| matches!(self.types.kind(ty),TyKind::ClassInst(id) if self.class_declaration(id).fields.iter().any(|field|field.name==key && hir_compat::hidden_field(field))))
            {
                self.read_dynamic(s.inst, object, value);
                return Ok(Ty::DYNAMIC);
            }
            return Ok(value);
        }
        self.facts.flags.uses_global_this = true;
        let key = match key {
            hir_compat::MemberKey::Named(name, _) => self.types.literal(self.ctx, name),
            hir_compat::MemberKey::Computed(Expr::String(name), _) => {
                self.types.literal(self.ctx, name)
            }
            // A local's type holds the names of a key, which reading it again keeps.
            hir_compat::MemberKey::Computed(index @ Expr::LocalGet(_), _) => {
                self.eval_expr(s, index)?
            }
            hir_compat::MemberKey::Computed(..) => Ty::DYNAMIC,
        };
        for alternative in self.types.alternatives(&key).to_vec() {
            match self.types.kind(alternative) {
                TyKind::Literal(name) => {
                    let name = name.get(self.ctx);
                    if crate::engine::boundary::global_property(name) {
                        self.facts.flags.homes.insert(Homes::of(&[Home::Global]));
                    }
                    self.facts.flags.homes.insert(Homes::binding(name));
                }
                _ if self.is_index(alternative) => {}
                _ => self.facts.flags.homes.insert(Homes::GLOBAL),
            }
        }
        Ok(Ty::DYNAMIC)
    }

    pub(super) fn record_conversion(
        &mut self,
        inst_id: InstanceId,
        expr: &Expr,
        conversion: ValueCoercion,
    ) {
        if let Some(site) = self.index.expressions.index(expr) {
            self.inst_sites[inst_id]
                .entry(site, SiteEntry::default)
                .conversion = Some(conversion);
        } else {
            debug_assert!(false, "unindexed operand");
        }
    }

    pub(super) fn clear_site(&mut self, inst: InstanceId, expr: &Expr) {
        if let Some(site) = self.index.expressions.index(expr)
            && let Some(entry) = self.inst_sites[inst].get_mut(site)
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
                self.record_conversion(inst_id, a, ValueCoercion::Zero);
            }
        } else {
            self.coerce_arguments(inst_id, args, arg_tys, elem_ty);
        }
    }

    /// A mutable alias may write any element admitted by its declared type, including through
    /// the fields of a record or nested containers passed into a dynamic context.
    pub(super) fn constrain_array_element(&mut self, source: Ty, destination: Ty) -> Option<Ty> {
        self.constrain_elements(source, destination, false)
    }

    fn constrain_elements(
        &mut self,
        source: Ty,
        destination: Ty,
        erase_signatures: bool,
    ) -> Option<Ty> {
        if erase_signatures
            && matches!(self.types.kind(destination), TyKind::Signature { .. })
            && self.types.has_func(source)
        {
            self.make_dynamic(source);
            return None;
        }
        let target_element = match self.types.kind(destination) {
            TyKind::Dynamic => Some(Ty::DYNAMIC),
            TyKind::Array(element) => Some(element),
            _ => None,
        };
        let source_kind = self.types.kind(source);
        let target_kind = self.types.kind(destination);
        let (target, erase) = match source_kind {
            TyKind::Object { props, index: None } if destination == Ty::DYNAMIC => {
                let mut i = 0;
                while let Some(field) = self.types.object_slice(props).get(i) {
                    self.constrain_array_element(field.ty, Ty::DYNAMIC);
                    i += 1;
                }
                return None;
            }
            TyKind::Object { index: None, .. } if source != destination => {
                let props = shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                    .record(destination, 0)?;
                (
                    TyKind::Object { props, index: None },
                    erase_signatures || target_kind.nominal().is_some(),
                )
            }
            _ => (target_kind, erase_signatures),
        };
        if matches!(source_kind, TyKind::Tuple(_) | TyKind::Object { .. })
            && let Some(mut pairs) = self.types.storage_pairs(source_kind, target)
        {
            if source_kind != target {
                while let Some((from, to)) = pairs.next_match(self.types) {
                    self.constrain_elements(from, to, erase);
                }
            }
            return None;
        }
        match source_kind {
            TyKind::Array(from) => {
                let target = target_element?;
                self.constrain_elements(from, target, true);
                if let Some(loc) = self.types.tracked_array(source)
                    && let TyKind::Array(dest_elem) = self.types.kind(destination)
                    && !self.types.is_open(dest_elem)
                {
                    let (root, existing) = self.facts.resolve(loc);
                    if self
                        .facts
                        .can_share_elements(self.types, existing, dest_elem)
                    {
                        if !self.facts.declared_arrays.contains(root.index()) {
                            self.write_cell(loc, dest_elem);
                            return Some(dest_elem);
                        } else if dest_elem != Ty::DYNAMIC {
                            if self.types.has_tracked_array(existing) {
                                self.require_layout(existing, dest_elem);
                            } else {
                                self.facts.write(self.types, root, dest_elem);
                            }
                            return Some(dest_elem);
                        }
                    }
                }
                return None;
            }
            TyKind::Tuple(items) => {
                let target = target_element?;
                let mut i = 0;
                while let Some(&from) = self.types.ty_slice(items).get(i) {
                    self.constrain_elements(from, target, true);
                    i += 1;
                }
                return None;
            }
            TyKind::Union(items) => {
                let mut i = 0;
                while let Some(&from) = self.types.ty_slice(items).get(i) {
                    self.constrain_elements(from, destination, erase_signatures);
                    i += 1;
                }
                return None;
            }
            _ => {}
        }
        let TyKind::Cell { loc, kind } = self.types.kind(source) else {
            return None;
        };
        if !kind.is_array() {
            return None;
        }
        let element = match self.types.kind(destination) {
            TyKind::Dynamic => Ty::DYNAMIC,
            TyKind::Array(element) if !self.types.is_open(element) => element,
            _ => return None,
        };
        self.write_cell(loc, element);
        Some(element)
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

    /// The type of `expr`, a `Map` or `Set` constructed without type arguments or entries,
    /// written where a value of type `target` is wanted: TypeScript infers its type arguments
    /// from there.
    pub(super) fn contextual_collection(&mut self, expr: &Expr, target: Ty) -> Option<Ty> {
        let constructor = crate::source::constructors::collection(expr)?;
        let target = self.types.strip_nullish(target).0;
        let TyKind::Generic { base, .. } = self.types.kind(target) else {
            return None;
        };
        (constructor.types.is_empty()
            && constructor.init.is_none()
            && base.get(self.ctx) == constructor.kind.name()
            && !self.types.is_open(target))
        .then_some(target)
    }

    pub(super) fn record_coercion(
        &mut self,
        inst_id: InstanceId,
        expr: &Expr,
        src_ty: Ty,
        dst_ty: Ty,
    ) {
        self.observe_erased_rejections(inst_id, src_ty, dst_ty);
        if src_ty == Ty::DYNAMIC {
            self.constrain_references(self.operand(expr).origin, dst_ty);
        }
        // An array written where a dynamic value or an array of them is wanted holds dynamic
        // values, so its functions become function objects.
        if self.constrain_elements(src_ty, dst_ty, true) == Some(Ty::DYNAMIC)
            || dst_ty == Ty::DYNAMIC
        {
            return self.read_dynamic(inst_id, expr, src_ty);
        }
        self.clear_value_use(inst_id, expr);
        let destination_record = self.types.closed_record(dst_ty).or_else(|| {
            crate::shapes::generics::Resolver::new(self.ctx, self.decls, self.types)
                .record(dst_ty, 0)
        });
        if let (Some(source), Some(destination)) =
            (self.types.closed_record(src_ty), destination_record)
            && let Some(fields) =
                hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        {
            // Refresh field conversions even when the shapes now agree. An earlier pass
            // may have seen only the nullish branch of a field initializer.
            for (i, (name, value)) in fields.enumerate() {
                if let Some(from) = self
                    .types
                    .matching_field(source, i, |id| self.types.name_str(id) == name)
                    && let Some(to) = self
                        .types
                        .matching_field(destination, i, |id| id == from.name)
                {
                    self.record_coercion(inst_id, value, from.ty, to.ty);
                }
            }
        } else if src_ty != dst_ty {
            self.constrain_record(inst_id, self.operand(expr).origin, dst_ty);
        }
        // `Promise.resolve(value)` written where another settled type is wanted settles with the
        // value converted to it.
        if let (TyKind::Promise(from, _), TyKind::Promise(to, _)) =
            (self.types.kind(src_ty), self.types.kind(dst_ty))
            && from != to
            && let Some(SiteResolution::Static(crate::source::StaticMethod::Resolve)) =
                self.index.expressions.declared(expr)
            && let Some([value]) = hir_compat::call_arguments(expr)
        {
            self.record_coercion(inst_id, value, from, to);
        }
        if src_ty == Ty::BOTTOM || !matches!(self.types.kind(dst_ty), TyKind::Union(_)) {
            return;
        }
        if let (Ty::VOID, Some(states)) = self.types.strip_nullish(src_ty)
            && let (present, Some(allowed)) = self.types.strip_nullish(dst_ty)
            && present != Ty::VOID
            && states.join(allowed) == allowed
        {
            self.record_conversion(inst_id, expr, ValueCoercion::Absent { states, to: dst_ty });
            return;
        }
        self.track_function_escapes(dst_ty, inst_id);
        self.track_function_escapes(src_ty, inst_id);
        if let Some(conversion) = ValueCoercion::into_union(
            self.types,
            src_ty,
            dst_ty,
            &self.index.capture_free_templates,
            &self.facts.escaping,
        ) && !matches!(expr, Expr::Conditional { .. } | Expr::Logical { .. })
        {
            self.record_conversion(inst_id, expr, conversion);
        }
    }

    /// `expr` of type `ty`, read as a dynamic value that is not kept, as a serializer or
    /// ToPrimitive reads it: its functions become function objects, and an array keeps its
    /// element type.
    pub(super) fn read_dynamic(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) {
        self.clear_value_use(inst, expr);
        if ty != Ty::BOTTOM {
            self.track_function_escapes(ty, inst);
            self.expose(self.operand(expr).origin);
            self.make_dynamic(ty);
        }
    }

    fn clear_value_use(&mut self, inst: InstanceId, expr: &Expr) {
        if let Some(id) = self.index.expressions.index(expr)
            && let Some(entry) = self.inst_sites[inst].get_mut(id)
        {
            entry.conversion = None;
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
            .function_span(&self.index.view(self.instances[inst_id].template).name)
        {
            err = err.with_span(sp);
        }
        attach_inst_chain(
            &self.instances,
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
        for &local in index.template_captures(template) {
            if index.locals.rows[local]
                .flags
                .intersects(LocalFlags::BOXED_TRIGGER)
            {
                self.boxed_locals.insert(local.index());
            }
        }
    }
}
