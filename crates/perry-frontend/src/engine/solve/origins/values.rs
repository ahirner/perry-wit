//! Transfer evaluated operands in source order.
use super::*;

impl<'h> Solver<'h, '_> {
    /// Operands are the evaluated values of this invocation of evaluate_body.
    /// No lookup re-evaluates an expression or infers identity from its type.
    pub(in crate::engine::solve) fn operand(&self, expr: &Expr) -> Value {
        self.index
            .expressions
            .index(expr)
            .and_then(|id| self.operands.get(&id))
            .copied()
            .unwrap_or(Value::pending(Ty::BOTTOM))
    }

    pub(in crate::engine::solve) fn project(
        &mut self,
        owner: InstanceId,
        expr: &Expr,
        bases: Refs,
        key: Selector,
    ) -> Refs {
        let Some(index) = self.index.expressions.index(expr) else {
            return Refs::UNKNOWN;
        };
        self.load(Site::new(owner, Operation::Expression(index)), bases, key)
    }

    pub(super) fn load(&mut self, site: Site, bases: Refs, key: Selector) -> Refs {
        self.facts
            .load(&mut self.subscriptions, site.owner, site, bases, key)
    }

    pub(super) fn environment(&mut self, inst: InstanceId, owner: TemplateId) -> Refs {
        if self.instances[inst].template == owner {
            Refs::one(
                self.facts
                    .intern(Origin::Alloc(Site::new(inst, Operation::Frame))),
            )
        } else {
            self.facts.input(inst, Port::Environment(owner))
        }
    }

    fn closure_refs(&mut self, site: Site) -> Refs {
        let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
        let Operation::Expression(expr) = site.operation else {
            unreachable!()
        };
        if let Some(SiteResolution::Closure(identity) | SiteResolution::Boxed { identity, .. }) =
            self.inst_sites[site.owner]
                .get(expr)
                .and_then(|e| e.resolution)
        {
            let view = self.index.view(identity.template);
            for &id in view.captures {
                let Some(local) = self.index.local_idx(id) else {
                    continue;
                };
                let owner = self.index.locals.rows[local].owner;
                let refs = self.environment(site.owner, owner);
                self.store(
                    site.owner,
                    base,
                    Selector::Environment(owner),
                    Value {
                        ty: Ty::DYNAMIC,
                        refs,
                    },
                );
            }
            if view.captures_this {
                let refs = self.receiver_refs(site);
                self.store(
                    site.owner,
                    base,
                    Selector::This,
                    Value {
                        ty: Ty::DYNAMIC,
                        refs,
                    },
                );
            }
        }
        base
    }

    pub(super) fn receiver_refs(&mut self, site: Site) -> Refs {
        self.facts.input(site.owner, Port::Receiver)
    }

    /// Only actual values can settle to open. Layouts, suspended images and
    /// reserved but unwritten slots are outside this domain.
    pub(in crate::engine::solve) fn settle_references(&mut self) -> bool {
        let live = self.analysis_instances();
        let frames = self
            .instances
            .iter_enumerated()
            .filter(|(id, _)| live.contains(id.index()))
            .flat_map(|(_, inst)| {
                inst.activation
                    .locations()
                    .chain([inst.return_loc, inst.throw_loc])
            });
        let slots = self
            .facts
            .origins
            .objects
            .iter()
            .filter(|object| live.contains(self.facts.origins.owner(object.name).index()))
            .flat_map(|object| self.facts.origins.entries(object.slots).map(|row| row.slot));
        let pending: Vec<_> = frames
            .chain(slots)
            .filter(|&loc| {
                let Value { ty, refs } = self.facts.values[loc];
                refs == Refs::Pending
                    && ty != Ty::BOTTOM
                    && self.types.may_reference(ty)
                    && self.subscriptions.observed(Fact::Storage(loc))
            })
            .collect();
        for &loc in &pending {
            self.facts.write_refs(loc, Refs::UNKNOWN);
        }
        !pending.is_empty()
    }

    pub(in crate::engine::solve) fn seed_inputs(&mut self, inst: InstanceId) {
        let view = self.index.view(self.instances[inst].template);
        let mut position = 0;
        for param in view.source_params() {
            if Some(param.id) == view.argc {
                continue;
            }
            let port = Port::Parameter(position);
            position += 1;
            let Some(local) = self.index.local_idx(param.id) else {
                continue;
            };
            let Some(loc) = self.local_location(inst, local) else {
                continue;
            };
            let ty = self.facts[loc];
            if ty != Ty::BOTTOM && self.types.may_reference(ty) {
                let refs = self.facts.input(inst, port);
                self.bind_value(inst, local, Value { ty, refs });
            }
        }
    }

    pub(in crate::engine::solve) fn store_initial_field(
        &mut self,
        owner: InstanceId,
        name: &str,
        value: Value,
    ) {
        let key = Selector::Field(self.types.intern_name(name));
        let base = self.facts.input(owner, Port::Receiver);
        self.store(owner, base, key, value);
    }

    pub(in crate::engine::solve) fn bind_value(
        &mut self,
        inst: InstanceId,
        local: LocalIdx,
        value: Value,
    ) {
        let info = self.index.locals.rows[local];
        if info.flags.contains(LocalFlags::CAPTURED) || info.owner != self.instances[inst].template
        {
            let base = self.environment(inst, info.owner);
            self.store(inst, base, Selector::Capture(local), value);
        }
        if let Some(loc) = self.local_location(inst, local) {
            if info.owner == self.instances[inst].template {
                self.facts.write_refs(loc, value.refs);
            }
            // An uninitialized binding reads as undefined. An assignment whose
            // value is still pending must wait for that value instead.
            if value.ty == Ty::BOTTOM
                && info.flags.contains(LocalFlags::DEFERRED)
                && self.facts.pending_assignments.insert(loc.index())
            {
                self.facts.mark(Fact::Storage(loc));
            }
        }
    }

    fn local_refs(&mut self, site: Site, id: LocalId) -> Refs {
        let Some(local) = self.index.local_idx(id) else {
            return Refs::UNKNOWN;
        };
        let info = self.index.locals.rows[local];
        if info.flags.contains(LocalFlags::CAPTURED)
            || info.owner != self.instances[site.owner].template
        {
            let base = self.environment(site.owner, info.owner);
            return self.load(site, base, Selector::Capture(local));
        }
        let Some(loc) = self.local_location(site.owner, local) else {
            return Refs::UNKNOWN;
        };
        self.subscriptions.read(site.owner, Fact::Storage(loc));
        self.facts.values[loc].refs
    }

    pub(super) fn selector(&mut self, receiver: Ty, key: hir_compat::MemberKey<'_>) -> Selector {
        let ty = self.types.strip_nullish(receiver).0;
        let kind = self.types.kind(ty);
        if matches!(
            kind,
            TyKind::Object { index: Some(_), .. }
                | TyKind::Cell {
                    kind: CellKind::Dict,
                    ..
                }
        ) {
            return Selector::Index;
        }
        let name = match key {
            hir_compat::MemberKey::Computed(Expr::String(name), _) => name.as_str(),
            hir_compat::MemberKey::Named(name, _) => name,
            hir_compat::MemberKey::Computed(expr, _) => {
                if let Some(i) = hir_compat::tuple_position(expr) {
                    return match kind {
                        TyKind::Tuple(_) | TyKind::Dynamic | TyKind::Open => Selector::Item(i),
                        TyKind::Array(_) | TyKind::Cell { .. } => Selector::Element,
                        _ => Selector::Field(self.types.intern_name(&i.to_string())),
                    };
                }
                if self.is_index(self.operand(expr).ty)
                    && matches!(
                        kind,
                        TyKind::Tuple(_) | TyKind::Array(_) | TyKind::Cell { .. }
                    )
                {
                    return Selector::Element;
                }
                return Selector::Any;
            }
        };
        if let Ok(i) = name.parse::<u32>()
            && i < u32::MAX
            && i.to_string() == name
        {
            match kind {
                TyKind::Tuple(_) | TyKind::Dynamic | TyKind::Open => {
                    return Selector::Item(i as usize);
                }
                TyKind::Array(_) | TyKind::Cell { .. } => return Selector::Element,
                _ => {}
            }
        }
        Selector::Field(self.types.intern_name(name))
    }

    fn stored_items(&mut self, owner: InstanceId, base: Refs, items: &[Expr], tuple: bool) {
        for (i, item) in items.iter().enumerate() {
            let key = if tuple {
                Selector::Item(i)
            } else {
                Selector::Element
            };
            self.store(owner, base, key, self.operand(item));
        }
    }

    fn copy_fields(&mut self, site: Site, to: Refs, from: Value, exclude: &[String]) {
        let Some(props) = self.object_props_of(from.ty) else {
            let refs = self.load(site, from.refs, Selector::Any);
            self.store(
                site.owner,
                to,
                Selector::Any,
                Value {
                    ty: Ty::DYNAMIC,
                    refs,
                },
            );
            return;
        };
        for prop in props {
            if exclude.iter().any(|k| k == self.types.name_str(prop.name)) {
                continue;
            }
            let key = Selector::Field(prop.name);
            let refs = self.load(site, from.refs, key);
            self.store(site.owner, to, key, Value { ty: prop.ty, refs });
        }
    }

    /// Nullish initializers have no present carrier. The literal reads its own
    /// projected writes, including writes through a structurally different formal.
    pub(in crate::engine::solve) fn closed_object(&mut self, mut props: Vec<ObjectProp>) -> Ty {
        if let Some((reader, expr)) = self.active_site {
            for field in &mut props {
                if self.types.is_nullish_only(field.ty) {
                    let site = Site::new(reader, Operation::Expression(expr));
                    let object = self.facts.intern(Origin::Alloc(site));
                    let slot = self
                        .facts
                        .slot(Target::Named(object), Selector::Field(field.name));
                    let stored = self.read_loc(slot, reader);
                    if stored != Ty::BOTTOM && !self.types.accepts(field.ty, stored) {
                        field.ty = Ty::DYNAMIC;
                    }
                }
            }
        }
        self.types.object(&props, None)
    }

    pub(in crate::engine::solve) fn complete_value(
        &mut self,
        owner: InstanceId,
        expr: &'h Expr,
        ty: Ty,
    ) -> Value {
        let Some(index) = self.index.expressions.index(expr) else {
            return Value::pending(ty);
        };
        let site = Site::new(owner, Operation::Expression(index));
        let applied = self.apply_site(site, index, expr);
        let refs = match applied {
            Some(_) if ty != Ty::BOTTOM && !self.types.may_reference(ty) => Refs::EMPTY,
            Some(refs) => refs,
            None => self.expression_refs(site, expr, ty),
        };
        self.constrain_references(refs, ty);
        let value = Value { ty, refs };
        self.operands.insert(index, value);
        value
    }

    pub(in crate::engine::solve) fn constrain_references(&mut self, refs: Refs, view: Ty) {
        if !matches!(
            self.types.kind(view),
            TyKind::Array(_) | TyKind::Cell { .. }
        ) {
            return;
        }
        self.for_origins(refs, |solver, origin| {
            if let Some(layout) = solver.allocation_layout(origin) {
                if solver.types.array_storage_loc(view).is_some() {
                    solver.require_layout(view, layout);
                } else {
                    solver.constrain_array_element(layout, view);
                }
            }
        });
    }

    /// All contexts of a site share one emitted instruction.
    pub(super) fn allocation_site(&self, id: OriginId) -> Option<SiteResolution> {
        let Origin::Alloc(site) = self.facts.origins.objects[id].name else {
            return None;
        };
        let Operation::Expression(index) = site.operation else {
            return None;
        };
        self.inst_sites[site.owner].get(index)?.resolution
    }

    pub(super) fn allocation_layout(&self, id: OriginId) -> Option<Ty> {
        match self.allocation_site(id)? {
            SiteResolution::TypedArray(ty) => Some(ty),
            _ => None,
        }
    }

    /// The effect carries the element after conversion to a fixed array view.
    /// The assignment expression itself still returns its original operand.
    pub(in crate::engine::solve) fn store_member(
        &mut self,
        owner: InstanceId,
        base: Value,
        key: Selector,
        mut value: Value,
    ) {
        if key == Selector::Element && value.ty == Ty::DYNAMIC {
            let array = self.types.strip_nullish(base.ty).0;
            if let TyKind::Array(element) = self.types.kind(array)
                && self.types.tracked_array(array).is_none()
                && self.types.fixes_layout(element)
            {
                value.ty = element;
            }
        }
        self.store(owner, base.refs, key, value);
    }

    fn expression_refs(&mut self, site: Site, expr: &'h Expr, ty: Ty) -> Refs {
        let reader = site.owner;
        if let Some(local) = self.index.expressions.static_field(expr) {
            let frame = self.environment(reader, TemplateId::INIT);
            let key = Selector::Capture(local);
            if let Expr::StaticFieldSet { value, .. } = expr {
                let stored = self.operand(value);
                self.store(reader, frame, key, stored);
                return stored.refs;
            }
            return self.load(site, frame, key);
        }
        if let Some((object, key, value)) = hir_compat::member_assignment(expr) {
            let base = self.operand(object);
            let key = self.selector(base.ty, key);
            let stored = self.operand(value);
            self.store_member(reader, base, key, stored);
            return stored.refs;
        }
        if let Expr::LocalSet(id, rhs) = expr
            && let Some(local) = self.index.local_idx(*id)
        {
            let value = self.operand(rhs);
            self.bind_value(reader, local, value);
            return value.refs;
        }
        match expr {
            Expr::ArrayPush {
                array_id, value, ..
            }
            | Expr::ArrayPushSpread {
                array_id,
                source: value,
            } => {
                let base = self.local_refs(site, *array_id);
                let mut value = self.operand(value);
                if matches!(expr, Expr::ArrayPushSpread { .. }) {
                    value.refs = self.load(site, value.refs, Selector::Element);
                    value.ty = self.types.listed(value.ty).unwrap_or(Ty::BOTTOM);
                }
                self.store(reader, base, Selector::Element, value);
            }
            Expr::PropertyUpdate {
                object, property, ..
            } => {
                let key = Selector::Field(self.types.intern_name(property));
                self.store(
                    reader,
                    self.operand(object).refs,
                    key,
                    Value::scalar(Ty::NUMBER),
                );
            }
            Expr::IndexUpdate { object, index, .. } => {
                let base = self.operand(object);
                let key = self.selector(base.ty, hir_compat::MemberKey::Computed(index, 0));
                self.store(reader, base.refs, key, Value::scalar(Ty::NUMBER));
            }
            Expr::Delete(target) => {
                if let Some((object, key)) = hir_compat::member(target) {
                    let base = self.operand(object);
                    let key = self.selector(base.ty, key);
                    self.store(reader, base.refs, key, Value::scalar(Ty::VOID));
                }
            }
            _ => {}
        }
        if let Expr::Await(inner, _) = expr {
            let from = self.operand(inner);
            if self.types.is_promise_ty(from.ty) {
                let reason = self.load(site, from.refs, Selector::Rejected);
                self.raised.refs = self.facts.origins.join(self.raised.refs, reason);
            }
        }
        if ty == Ty::BOTTOM {
            return Refs::Pending;
        }
        if !self.types.may_reference(ty) {
            return Refs::EMPTY;
        }
        if let Some(record) = self.index.locals.expression(expr) {
            use hir_compat::RecordExpr::*;
            return match record {
                Value(value) | Payload(_, value) | RequireObject(value) => self.operand(value).refs,
                RestAppend(array, item) => {
                    let base = self.operand(array).refs;
                    self.store(reader, base, Selector::Element, self.operand(item));
                    base
                }
                _ => Refs::EMPTY,
            };
        }
        if let Some(SiteResolution::Static(method)) = self.index.expressions.declared(expr)
            && let Some((args, _)) = hir_compat::call_arguments(expr)
        {
            use crate::source::StaticMethod;
            let source = args
                .first()
                .map_or_else(|| Value::scalar(Ty::VOID), |e| self.operand(e));
            if matches!(method, StaticMethod::Resolve) && self.types.is_promise_ty(source.ty) {
                return source.refs;
            }
            let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
            match method {
                StaticMethod::Resolve => self.store(reader, base, Selector::Fulfilled, source),
                StaticMethod::Reject => self.store(reader, base, Selector::Rejected, source),
                _ => {}
            }
            return base;
        }
        if let Expr::Call { callee, args, .. } = expr
            && let Some(hir_compat::RuntimeCall::CopyArraySlots(first, rest)) =
                hir_compat::runtime_call(callee, args)
        {
            let dest = Refs::one(self.facts.intern(Origin::Alloc(site)));
            for item in std::iter::once(first).chain(rest) {
                let source = self.operand(item);
                let refs = self.load(site, source.refs, Selector::Element);
                let ty = self.types.listed(source.ty).unwrap_or(Ty::BOTTOM);
                self.store(reader, dest, Selector::Element, Value { ty, refs });
            }
            return dest;
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            let base = self.operand(object);
            let key = self.selector(base.ty, key);
            return self.load(site, base.refs, key);
        }
        if let Some(fields) =
            hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        {
            let refs = Refs::one(self.facts.intern(Origin::Alloc(site)));
            for (name, value) in fields {
                let key = Selector::Field(self.types.intern_name(name));
                self.store(reader, refs, key, self.operand(value));
            }
            return refs;
        }
        match expr {
            Expr::LocalGet(id) => self.local_refs(site, *id),
            Expr::This => self.receiver_refs(site),
            Expr::Conditional {
                then_expr: a,
                else_expr: b,
                ..
            }
            | Expr::Logical {
                left: a, right: b, ..
            } => self
                .facts
                .origins
                .join(self.operand(a).refs, self.operand(b).refs),
            Expr::ScopedTemp { body, .. }
            | Expr::ObjectSeal(body)
            | Expr::ObjectFreeze(body)
            | Expr::ObjectPreventExtensions(body) => self.operand(body).refs,
            Expr::Sequence(parts) => {
                if let Some(items) = hir_compat::const_tuple(parts) {
                    let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
                    self.stored_items(reader, base, items, true);
                    base
                } else {
                    parts
                        .last()
                        .map_or(Refs::EMPTY, |last| self.operand(last).refs)
                }
            }
            Expr::Array(items, _) => {
                let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
                self.stored_items(
                    reader,
                    base,
                    items,
                    matches!(self.types.kind(ty), TyKind::Tuple(_)),
                );
                base
            }
            Expr::ArraySpread(items) => {
                use perry_hir::ir::ArrayElement;
                let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
                for item in items {
                    let value = match item {
                        ArrayElement::Expr(e) => self.operand(e),
                        ArrayElement::Hole => Value {
                            ty: Ty::VOID,
                            refs: Refs::EMPTY,
                        },
                        ArrayElement::Spread(e) => {
                            let from = self.operand(e);
                            let refs = self.load(site, from.refs, Selector::Element);
                            let element = self.types.listed(from.ty).unwrap_or(Ty::BOTTOM);
                            Value { ty: element, refs }
                        }
                    };
                    self.store(reader, base, Selector::Element, value);
                }
                base
            }
            Expr::ObjectSpread { parts } => {
                let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
                for part in parts {
                    let value = self.operand(part.value());
                    if let Some(name) = hir_compat::static_property(part) {
                        let key = Selector::Field(self.types.intern_name(name));
                        self.store(reader, base, key, value);
                    } else if part.defines_key() {
                        self.store(reader, base, Selector::Any, value);
                    } else {
                        self.copy_fields(site, base, value, &[]);
                    }
                }
                base
            }
            Expr::ObjectRest {
                object,
                exclude_keys,
                ..
            } => {
                let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
                self.copy_fields(site, base, self.operand(object), exclude_keys);
                base
            }
            Expr::Await(inner, _) => {
                let promise = self.operand(inner);
                if self.types.is_promise_ty(promise.ty) {
                    self.load(site, promise.refs, Selector::Fulfilled)
                } else {
                    promise.refs
                }
            }
            Expr::Closure { .. } | Expr::FuncRef(_) => self.closure_refs(site),
            Expr::New { args, .. } if self.types.array_storage_loc(ty).is_some() => {
                let base = Refs::one(self.facts.intern(Origin::Alloc(site)));
                if !matches!(args.as_slice(), [item] if matches!(self.types.widened(self.operand(item).ty), Ty::NUMBER | Ty::INT32))
                {
                    self.stored_items(reader, base, args, false);
                }
                base
            }
            Expr::Object(_) | Expr::New { .. } | Expr::MapNew => {
                Refs::one(self.facts.intern(Origin::Alloc(site)))
            }
            _ => Refs::UNKNOWN,
        }
    }
}
