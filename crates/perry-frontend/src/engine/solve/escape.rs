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
            && !self.facts.query(owner, Flag::Identity(template))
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
        self.facts.subscriptions.changed = true;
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
                    self.facts.write(self.types, cloc, self.held(loc));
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

    pub(super) fn escape_thrown(&mut self, thrown: Ty) {
        for i in 0..self.types.alternatives(thrown).len() {
            let alternative = self.types.alternatives(thrown)[i];
            self.facts.flags.throws_symbol |= matches!(
                self.types.kind(alternative),
                TyKind::Symbol | TyKind::Dynamic | TyKind::Open
            );
            if !self.native_error(alternative) {
                self.make_dynamic(alternative);
            }
        }
    }

    /// Give each evaluation of the closure `template` an environment that identifies it.
    pub(super) fn identify(&mut self, template: TemplateId) {
        if self.facts.identified.insert(template.index()) {
            self.facts.mark(Fact::Flag(Flag::Identity(template)));
        }
    }

    fn track_function_escapes(&mut self, ty: Ty, reader: InstanceId) {
        for id in self.types.func_members(ty) {
            self.facts
                .subscriptions
                .read(reader, Fact::Flag(Flag::Escape(id.template)));
        }
    }

    pub(super) fn is_tagged_func_union(&mut self, ty: Ty, reader: InstanceId) -> bool {
        if !matches!(self.types.kind(ty), TyKind::Union(_)) {
            return false;
        }
        self.track_function_escapes(ty, reader);
        let (capture_free, escaping) = (&self.index.capture_free_templates, &self.facts.escaping);
        self.types
            .functions::<_, ()>(ty, |id| {
                (id.zero_sized(capture_free) || escaping.contains(id.template.index()))
                    .then_some(())
            })
            .is_some()
    }

    pub(super) fn mark_escaping_env(&mut self, ty: Ty) {
        for identity in self.types.func_members(ty) {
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
            TyKind::Symbol => &[Home::SymbolPrototype],
            kind if kind.is_array() || matches!(kind, TyKind::Layout(Layout::Tuple(_))) => {
                &[Home::ArrayPrototype]
            }
            _ => match kind.scalar() {
                Some(ValueKind::String) => &[Home::StringPrototype],
                Some(ValueKind::Number) => &[Home::NumberPrototype],
                Some(ValueKind::Boolean) => &[Home::BooleanPrototype],
                Some(ValueKind::BigInt) => &[Home::BigIntPrototype],
                _ => (kind.home()).map_or(&[], Home::chain),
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

    /// Dynamic code can store any declared entry in a collection or dictionary.
    fn open_entries(&mut self, collection: Ty) {
        let declared = self.types.annotation(collection);
        if self.types.object_of(collection).is_none() {
            return;
        }
        let (Some(declared), Some(layout)) =
            (self.types.layout(declared), self.types.layout(collection))
        else {
            return;
        };
        if !matches!(layout, Layout::Collection { .. } | Layout::Dictionary(_))
            || !(self.types.children(layout)).any(|slot| matches!(slot, Ty::BOTTOM | Ty::NEVER))
        {
            return;
        }
        let entry = self.map_slots(
            declared,
            Some(layout),
            |solver, declared, slot| match slot {
                Some(Ty::BOTTOM | Ty::NEVER) => match solver.realize(Ty::BOTTOM, declared) {
                    Ty::BOTTOM => Ty::DYNAMIC,
                    entry => entry,
                },
                _ => slot.unwrap_or(Ty::BOTTOM),
            },
        );
        self.types.store(collection, entry);
    }

    /// Dynamic code can hold a value of type `ty`, and everything that the value holds.
    #[track_caller]
    pub(super) fn make_dynamic(&mut self, ty: Ty) {
        self.box_parts(ty, true);
    }

    /// The runtime reads a value of type `ty` as a dynamic one and keeps no reference to it.
    pub(super) fn view_dynamic(&mut self, ty: Ty) {
        self.box_parts(ty, false);
    }

    /// Records the runtime protocols and boxing requirements of a type.
    #[track_caller]
    fn box_parts(&mut self, ty: Ty, held: bool) {
        match self.types.kind(ty) {
            TyKind::Bottom
            | TyKind::Open
            | TyKind::Dynamic
            | TyKind::Never
            | TyKind::Void
            | TyKind::Null
            | TyKind::Timer
            | TyKind::BoxedReason
            | TyKind::WitCarrier(_)
            | TyKind::Variant(_)
            | TyKind::Layout(Layout::Function(Callee::Declared { .. })) => return,
            TyKind::String | TyKind::Literal(_) => {
                debug_assert!(
                    self.facts
                        .flags
                        .homes
                        .intersects(Homes::of(&[Home::StringPrototype]))
                );
                return;
            }
            TyKind::Boolean | TyKind::BooleanLiteral(_) => {
                self.facts.reach(Homes::of(&[Home::BooleanPrototype]));
                return;
            }
            TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_) => {
                self.facts.reach(Homes::of(&[Home::NumberPrototype]));
                return;
            }
            TyKind::BigInt => {
                self.facts.reach(Homes::of(&[Home::BigIntPrototype]));
                return;
            }
            TyKind::Symbol => {
                self.facts.reach(Homes::of(&[Home::SymbolPrototype]));
                return;
            }
            TyKind::Regex(_) => {
                self.facts.reach(Homes::of(&[Home::RegExpPrototype]));
                self.facts.add_source(DynamicSource::PrototypeConversion);
                return;
            }
            _ => {}
        }
        if self.dynamic_types.contains(ty.index()) && !(held && self.heap.hides(ty)) {
            return;
        }
        debug_assert!(self.dynamic_pending.is_empty());
        let mut pending = std::mem::take(&mut self.dynamic_pending);
        let mut visited = BitSet::default();
        pending.push(ty);
        let mut converts = false;
        let mut fixed = true;
        while let Some(item) = pending.pop() {
            for alternative in self.types.alternatives(item).to_vec() {
                // The parent and the prototype of a class instance are no part of its layout.
                let object = self.types.object_of(alternative).is_some()
                    && self.types.class_of(alternative).is_none();
                let boxed = self.dynamic_types.contains(alternative.index());
                if boxed && !(held && self.heap.hides(alternative))
                    || !visited.insert(alternative.index())
                {
                    continue;
                }
                if object {
                    self.dynamic_types.insert(alternative.index());
                }
                let kind = self.types.kind(alternative);
                if held && kind.refers() {
                    self.expose(alternative);
                }
                let homes = self.direct_homes(kind);
                converts |= homes.intersects(Homes::of(&[
                    Home::DatePrototype,
                    Home::RegExpPrototype,
                    Home::URLPrototype,
                ]));
                self.facts.reach(homes);
                let template = match kind {
                    // A dynamic read reaches every field, index value, element, tuple item and
                    // type argument.
                    TyKind::Caught(reason) => {
                        self.observe_exception(reason);
                        continue;
                    }
                    TyKind::Layout(Layout::Promise(value, reason)) => {
                        self.observe_exception(reason);
                        pending.push(value);
                        continue;
                    }
                    TyKind::Layout(
                        Layout::Record(_)
                        | Layout::Dictionary(_)
                        | Layout::Array(_)
                        | Layout::Tuple(_)
                        | Layout::Collection { .. },
                    ) => {
                        if matches!(
                            kind,
                            TyKind::Layout(Layout::Record(_) | Layout::Dictionary(_))
                        ) {
                            self.mark_exception_observed(alternative);
                        }
                        if matches!(kind, TyKind::Layout(Layout::Array(_))) {
                            self.facts.add_source(DynamicSource::DynamicArray);
                        }
                        self.open_entries(alternative);
                        pending.extend(self.types.children(self.types.kind(alternative)));
                        continue;
                    }
                    TyKind::Layout(Layout::Function(Callee::Body(identity))) => {
                        self.facts.escape(self.index, identity);
                        Some(identity.template)
                    }
                    TyKind::Layout(Layout::Instance { class: id, .. }) => {
                        fixed = false;
                        pending.extend(self.types.children(kind));
                        let instance = &self.class_insts[id];
                        let class = instance.class;
                        let parent = instance.parent;
                        if let Some(parent) = parent {
                            pending.push(self.class_insts[parent].ty);
                        }
                        if self.facts.reads_constructor && self.facts.flags.mutates_dynamic {
                            self.facts.escape_constructor(self.index, class);
                        }
                        self.index.class(class).identity_template()
                    }
                    TyKind::Layout(Layout::Function(Callee::Constructor(id))) => {
                        self.facts.escape_constructor(self.index, id);
                        continue;
                    }
                    _ => continue,
                };
                self.facts.mark_dynamic(template);
            }
        }
        if converts {
            self.facts.add_source(DynamicSource::PrototypeConversion);
        }
        if fixed {
            self.dynamic_types.insert(ty.index());
        }
        self.dynamic_pending = pending;
    }

    /// Makes dynamic what the runtime needs as an object to list or copy the own properties of
    /// `ty`: a function, an error, and the functions in the fields of a plain object. A class
    /// instance's methods live on its prototype, which own keys do not list.
    pub(super) fn box_own_properties(&mut self, ty: Ty) {
        for alternative in self.types.alternatives(ty).to_vec() {
            let kind = self.types.kind(alternative);
            if matches!(
                kind,
                TyKind::Layout(Layout::Record(_) | Layout::Dictionary(_))
            ) {
                let methods: Vec<Ty> = (self.types.children(kind))
                    .filter(|&field| self.types.has_func(field))
                    .collect();
                for method in methods {
                    self.make_dynamic(method);
                }
            } else if matches!(kind, TyKind::Layout(Layout::Function(_)))
                || self.native_error(alternative)
            {
                self.make_dynamic(alternative);
            }
        }
    }

    /// Records the objects whose built-in functions a value of type `ty` reaches through its
    /// prototype chain, leaving an object static: a key test reads none of its properties.
    /// Lowering boxes a function value, which needs its dispatcher arm.
    pub(super) fn reach_homes(&mut self, ty: Ty) {
        for alternative in self.types.alternatives(ty).to_vec() {
            let kind = self.types.kind(alternative);
            self.facts.reach(self.direct_homes(kind));
            match kind {
                TyKind::Layout(Layout::Function(Callee::Body(_) | Callee::Constructor(_))) => {
                    self.make_dynamic(alternative)
                }
                TyKind::Layout(Layout::Instance { class: id, .. }) => {
                    if let Some(parent) = self.class_insts[id].parent {
                        self.reach_homes(self.class_insts[parent].ty);
                    }
                }
                _ => {}
            }
        }
    }

    /// A property reference needs the function object, even for a write with no later read.
    pub(super) fn eval_object(
        &mut self,
        s: &mut EvalState,
        object: &'h Expr,
        key: hir_compat::MemberKey<'h>,
    ) -> Result<Ty> {
        let ty = self.eval_receiver(s, object, key)?;
        if self.types.has_func(ty) {
            self.make_dynamic(ty);
            return Ok(Ty::DYNAMIC);
        }
        Ok(ty)
    }

    pub(super) fn global_binding(&mut self, reader: InstanceId, name: &str) -> Result<()> {
        self.facts.flags.uses_global_this = true;
        self.facts.reach(Homes::binding(name));
        if let Some(template) = self.index.builtin_at(Homes::of(&[Home::Global]), name) {
            self.boxed_arm(template.uncaptured(), reader)?;
        }
        Ok(())
    }

    /// The object of a member access under `key`. The global object there does not escape: it
    /// reaches the homes of the global bindings that the key names, as a read of each binding
    /// does, and every home only under a key that may name any.
    pub(super) fn eval_receiver(
        &mut self,
        s: &mut EvalState,
        object: &'h Expr,
        key: hir_compat::MemberKey<'h>,
    ) -> Result<Ty> {
        if !hir_compat::global_receiver(object) {
            let value = self.eval_expr(s, object)?;
            if let Some(key) = key.name()
                && !matches!(object, Expr::PrivateGuard { .. })
                && self.types.alternatives(value).iter().any(|&ty| {
                    self.types.class_of(ty).is_some_and(|class| {
                        let mut fields = self.class_declaration(class).fields.iter();
                        fields.any(|field| field.name == key && hir_compat::hidden_field(field))
                    })
                })
            {
                self.read_dynamic(s.inst, object, value);
                return Ok(Ty::DYNAMIC);
            }
            return Ok(value);
        }
        // The global binding helpers receive names the source sites already observed.
        if self.runs_natively(s.inst) {
            return Ok(self.complete_value(s.inst, object, Ty::DYNAMIC));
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
        for alternative in self.types.alternatives(key).to_vec() {
            match self.types.kind(alternative) {
                TyKind::Literal(name) => self.global_binding(s.inst, name.get(self.ctx))?,
                _ if self.is_index(alternative) => {}
                _ => self.facts.reach(Homes::GLOBAL),
            }
        }
        Ok(self.complete_value(s.inst, object, Ty::DYNAMIC))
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
        let array = self.settled(arr_def);
        let Some(Layout::Array(elem_ty)) = self.types.layout(array) else {
            return;
        };
        for (expr, &ty) in args.iter().zip(arg_tys) {
            self.record_coercion(inst_id, expr, ty, elem_ty);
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
        if self.is_boxed(dst_ty) {
            if matches!(
                self.types.layout(src_ty),
                Some(Layout::Array(Ty::BOTTOM | Ty::NEVER))
            ) {
                self.push_element(src_ty, Ty::DYNAMIC);
            }
            self.pass_dynamic(inst_id, expr, src_ty);
        }
    }

    #[track_caller]
    pub(super) fn box_function(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) {
        if self.types.has_func(ty) {
            self.pass_dynamic(inst, expr, ty);
        }
    }

    /// `expr` of type `ty`, read as a dynamic value that is not kept, as a serializer or
    /// ToPrimitive reads it. Only guest code that the read calls can hold the value.
    #[track_caller]
    pub(super) fn read_dynamic(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) {
        if self.is_plain(inst, ty) && !self.operand_may_call(inst, expr, ty, true) {
            self.view_dynamic(ty);
        } else {
            self.pass_dynamic(inst, expr, ty);
        }
    }

    /// Whether neither the value nor anything that it holds is or can have code of its own.
    pub(super) fn is_plain(&mut self, reader: InstanceId, ty: Ty) -> bool {
        let mut records = Vec::new();
        let runs = self.types.holds(ty, &mut |types, ty| {
            let kind = types.kind(ty);
            match kind {
                TyKind::Layout(Layout::Record(_)) => {
                    records.push(ty);
                    false
                }
                TyKind::Layout(layout) => !matches!(
                    layout,
                    Layout::Array(_) | Layout::Tuple(_) | Layout::Dictionary(_)
                ),
                TyKind::Union(_) => false,
                _ => ty == Ty::DYNAMIC || kind.refers(),
            }
        });
        !runs && (records.into_iter()).all(|record| self.copy_shape(reader, record).is_some())
    }

    /// `expr` of type `ty` handed to dynamic code: its functions become function objects, and an
    /// array keeps its element type.
    #[track_caller]
    pub(super) fn pass_dynamic(&mut self, inst: InstanceId, expr: &Expr, ty: Ty) {
        if ty != Ty::BOTTOM {
            self.track_function_escapes(ty, inst);
            self.make_dynamic(ty);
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
        s: &EvalState,
        err: Diagnostic,
        byte_offset: u32,
    ) -> Diagnostic {
        self.annotate_inst_error(s.inst, err, byte_offset, s.current_span)
    }

    /// The members of `ty` meet in one slot.
    pub(super) fn share_slot(&mut self, ty: Ty) {
        self.mark_escaping_env(ty);
        if ty != Ty::DYNAMIC && self.is_boxed(ty) {
            self.types.keep_records(ty);
            self.make_dynamic(ty);
        }
    }
}

impl Facts {
    fn escape(&mut self, index: &ModuleIndex<'_>, identity: FuncIdentity) {
        let template = identity.template;
        if identity.zero_sized(&index.capture_free_templates)
            || !self.escaping.insert(template.index())
        {
            return;
        }
        self.mark(Fact::Flag(Flag::Escape(template)));
    }
}
