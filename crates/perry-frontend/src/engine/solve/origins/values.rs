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

    pub(in crate::engine::solve) fn step_result(
        &mut self,
        inst: InstanceId,
        expr: &Expr,
    ) -> Provenance {
        let Some(index) = self.index.expressions.index(expr) else {
            return Provenance::UNKNOWN;
        };
        self.iteration_result(Site::new(inst, Operation::Step(index)), self.operand(expr))
    }

    pub(super) fn iteration_result(&mut self, site: Site, value: Value) -> Provenance {
        let result = self.facts.allocation(site);
        let field = Selector::Field(self.types.intern_name("value"));
        self.store(site.owner, result, field, value);
        result
    }

    pub(in crate::engine::solve) fn project(
        &mut self,
        owner: InstanceId,
        expr: &Expr,
        bases: Provenance,
        key: Selector,
    ) -> Provenance {
        let Some(index) = self.index.expressions.index(expr) else {
            return Provenance::UNKNOWN;
        };
        self.load(Site::new(owner, Operation::Expression(index)), bases, key)
    }

    pub(super) fn load(&mut self, site: Site, bases: Provenance, key: Selector) -> Provenance {
        let mut result = self.facts.load(&mut self.subscriptions, site, bases, key);
        if matches!(
            key,
            Selector::Field(_) | Selector::Index | Selector::Symbol(_) | Selector::Any
        ) {
            self.for_origins(bases, |solver, base| {
                let methods = solver.inherited_methods(site.owner, base, key);
                result = solver.facts.origins.join(result, methods);
            });
        }
        result
    }

    fn inherited_methods(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        key: Selector,
    ) -> Provenance {
        let homes = match self.facts.origins.objects[base].name {
            Origin::Input(_, Port::Function(code)) => self
                .builtin_row(code)
                .filter(|row| row.home == Home::Global)
                .map_or(&[][..], |row| Home::statics(row.key.name())),
            Origin::Alloc(Site {
                operation: Operation::Builtin(home, _),
                ..
            }) => home.chain(),
            _ => return Provenance::Pending,
        };
        let mut methods = Provenance::Pending;
        if !homes.is_empty() {
            let homes = Homes::of(homes);
            for (template, row) in self.index.builtins() {
                if row.data().is_some()
                    || !row.keys_at(homes).any(|member| match member {
                        BuiltinKey::Name(name) => {
                            key.overlaps(Selector::Field(self.types.intern_name(name)))
                        }
                        BuiltinKey::Symbol(name) => key.overlaps(self.symbol_selector(name)),
                        _ => false,
                    })
                {
                    continue;
                }
                self.facts.flags.homes.insert(homes);
                self.subscriptions.read(reader, Fact::Dynamic(template));
                if let Some(arm) = self.template_uses[template].arm {
                    let method = self.facts.input(reader, Port::Function(Code::Arm(arm)));
                    methods = self.facts.origins.join(methods, method);
                }
            }
        }
        methods
    }

    fn symbol_selector(&mut self, name: &'static str) -> Selector {
        self.selector(
            Ty::DYNAMIC,
            hir_compat::MemberKey::Computed(&Expr::WellKnownSymbol(name), 0),
        )
    }

    pub(in crate::engine::solve) fn iterated_origin(
        &mut self,
        owner: InstanceId,
        expr: &Expr,
    ) -> Provenance {
        let Some(index) = self.index.expressions.index(expr) else {
            return Provenance::UNKNOWN;
        };
        let site = Site::new(owner, Operation::Expression(index));
        self.iterator_item(site, self.operand(expr), None)
    }

    pub(super) fn iterator_item(
        &mut self,
        site: Site,
        source: Value,
        view: Option<perry_mir::iteration::IteratorView>,
    ) -> Provenance {
        use perry_mir::iteration::IteratorView;
        let view = view.or_else(|| {
            let ty = self.types.strip_nullish(source.ty).0;
            self.collection_kind(ty)
                .map(|k| IteratorView::Collection(k.default_view()))
        });
        let item = match view {
            Some(IteratorView::Collection(view)) => {
                let fields = Selector::COLLECTION.map(|key| self.load(site, source.origin, key));
                view.project(fields)
            }
            Some(IteratorView::Array(method)) => method.project([
                Provenance::EMPTY,
                self.load(site, source.origin, Selector::Element),
            ]),
            None => {
                let item = self.load(site, source.origin, Selector::Element);
                if source.ty == Ty::DYNAMIC
                    || builtins::generator(self.ctx, self.decls, self.types, source.ty).is_some()
                {
                    let next = self.implicit_next(site, source.origin);
                    return self.facts.origins.join(item, next);
                }
                return item;
            }
        };
        item.materialize(std::convert::identity, |parts| {
            let Operation::Expression(index) = site.operation else {
                return Provenance::UNKNOWN;
            };
            let pair = self
                .facts
                .allocation(Site::new(site.owner, Operation::Pair(index)));
            for (i, origin) in parts.into_iter().enumerate() {
                self.store(site.owner, pair, Selector::Item(i), Value::dynamic(origin));
            }
            pair
        })
    }

    pub(super) fn environment(&mut self, inst: InstanceId, owner: TemplateId) -> Provenance {
        if self.instances[inst].template == owner {
            self.facts.allocation(Site::new(inst, Operation::Frame))
        } else {
            self.facts.input(inst, Port::Environment(owner))
        }
    }

    pub(super) fn receiver_origin(&mut self, owner: InstanceId) -> Provenance {
        let input = self.facts.input(owner, Port::Receiver);
        let instance = &self.instances[owner];
        if let TemplateKind::ClassConstructor(class) = self.index.view(instance.template).kind
            && crate::source::has_parent(self.index.class(class).declaration)
        {
            let returned = self.subscribed_value(owner, instance.return_loc).origin;
            return self.facts.origins.join(input, returned);
        }
        input
    }

    fn closure_origin(&mut self, site: Site, resolution: Option<SiteResolution>) -> Provenance {
        let identity = match resolution {
            Some(SiteResolution::Boxed { arm, .. }) => {
                let identity = self.boxed[arm].identity;
                if self.index.view(identity.template).kind.shared_function() {
                    return self.facts.input(site.owner, Port::Function(Code::Arm(arm)));
                }
                Some(identity)
            }
            Some(SiteResolution::Closure(identity)) => Some(identity),
            _ => None,
        };
        let base = self.facts.allocation(site);
        if let Some(identity) = identity {
            for &local in self.index.template_captures(identity.template) {
                let owner = self.index.locals.rows[local].owner;
                let origin = self.environment(site.owner, owner);
                self.store(
                    site.owner,
                    base,
                    Selector::Environment(owner),
                    Value::dynamic(origin),
                );
            }
            if self.index.view(identity.template).captures_this {
                let origin = self.receiver_origin(site.owner);
                self.store(site.owner, base, Selector::This, Value::dynamic(origin));
            }
        }
        base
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
                let Value { ty, origin } = self.facts.values[loc];
                origin == Provenance::Pending
                    && ty != Ty::BOTTOM
                    && self.types.may_reference(ty)
                    && self.subscriptions.observed(Fact::Storage(loc))
            })
            .collect();
        for &loc in &pending {
            self.facts.write_origin(loc, Provenance::UNKNOWN);
        }
        !pending.is_empty()
    }

    pub(in crate::engine::solve) fn seed_inputs(&mut self, inst: InstanceId) {
        let view = self.index.view(self.instances[inst].template);
        use crate::engine::boundary::{MAP_GET, MAP_SET, SET_ADD};
        if let Some([_, _, sent, _]) = view.generator_controls
            && let Some(local) = self.index.local_idx(sent)
        {
            let argument = self.facts.input(inst, Port::Parameter(1));
            self.bind_value(inst, local, Value::dynamic(argument));
        }
        // Private entry arrays never alias guest arrays. Only keys and values escape.
        let script = crate::modules::runtime_member(&view.name);
        if script == Some(MAP_GET) {
            let receiver = self.receiver_origin(inst);
            let value = self.load(
                Site::new(inst, Operation::Frame),
                receiver,
                Selector::CollectionValue,
            );
            self.facts
                .write_origin(self.instances[inst].return_loc, value);
        }
        if let Some(ArgumentsUse::Object(id)) = view.arguments
            && let Some(local) = self.index.local_idx(id)
        {
            let args = self.facts.input(inst, Port::Pack(ArgumentPack::All));
            self.bind_value(inst, local, Value::dynamic(args));
        }
        for (i, param) in (u32::from(view.next_only())..).zip(view.source_params()) {
            let Some(local) = self.index.local_idx(param.id) else {
                continue;
            };
            let Some(loc) = self.local_location(inst, local) else {
                continue;
            };
            let ty = self.read_loc(loc, inst);
            if ty == Ty::BOTTOM {
                continue;
            }
            let slot = match (script, i) {
                (Some(MAP_SET | SET_ADD), 0) => Some(Selector::CollectionKey),
                (Some(MAP_SET), 1) => Some(Selector::CollectionValue),
                _ => None,
            };
            let origin = if self.types.may_reference(ty) {
                let port = if param.is_rest {
                    Port::Pack(ArgumentPack::Rest(i))
                } else {
                    Port::Parameter(i)
                };
                self.facts.input(inst, port)
            } else if let TemplateKind::ClassConstructor(class) = view.kind
                && self.index.class(class).direct_constructor
            {
                Provenance::Parameter(i)
            } else if slot.is_some() {
                Provenance::EMPTY
            } else {
                continue;
            };
            let value = Value { ty, origin };
            self.bind_value(inst, local, value);
            if let Some(slot) = slot {
                let receiver = self.receiver_origin(inst);
                self.store(inst, receiver, slot, value);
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
        mut value: Value,
    ) {
        // A saved opaque value has a stable name even when its source
        // is unknown. Further aliases keep this name along with the open bit.
        if value.origin.is_open() {
            let external = self
                .facts
                .allocation(Site::new(inst, Operation::Binding(local)));
            value.origin = self.facts.origins.join(value.origin, external);
        }
        let info = self.index.locals.rows[local];
        if info.flags.contains(LocalFlags::CAPTURED) || info.owner != self.instances[inst].template
        {
            let base = self.environment(inst, info.owner);
            self.store(inst, base, Selector::Capture(local), value);
        }
        if let Some(loc) = self.local_location(inst, local) {
            if info.owner == self.instances[inst].template {
                self.facts.write_origin(loc, value.origin);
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

    fn local_origin(&mut self, site: Site, id: LocalId) -> Provenance {
        let Some(local) = self.index.local_idx(id) else {
            return Provenance::UNKNOWN;
        };
        self.binding_origin(site, local)
    }

    fn binding_origin(&mut self, site: Site, local: LocalIdx) -> Provenance {
        let info = self.index.locals.rows[local];
        if info.flags.contains(LocalFlags::CAPTURED)
            || info.owner != self.instances[site.owner].template
        {
            let base = self.environment(site.owner, info.owner);
            return self.load(site, base, Selector::Capture(local));
        }
        let Some(loc) = self.local_location(site.owner, local) else {
            return Provenance::UNKNOWN;
        };
        self.subscriptions.read(site.owner, Fact::Storage(loc));
        self.facts.values[loc].origin
    }

    pub(super) fn selector(&mut self, receiver: Ty, key: hir_compat::MemberKey<'_>) -> Selector {
        if let hir_compat::MemberKey::Computed(expr, _) = key {
            if let Some(name) = expr.known_symbol() {
                return Selector::Symbol(Some(self.types.intern_name(&name)));
            }
            if self.operand(expr).ty == Ty::SYMBOL {
                return Selector::Symbol(None);
            }
        }
        let ty = self.types.strip_nullish(receiver).0;
        let kind = self.types.kind(ty);
        if matches!(kind, TyKind::Object { index: Some(_), .. }) {
            return Selector::Index;
        }
        let position = match key {
            hir_compat::MemberKey::Named(name, _) => {
                perry_mir::array_index(name.as_bytes()).map(|i| i as usize)
            }
            hir_compat::MemberKey::Computed(expr, _) => hir_compat::tuple_position(expr),
        };
        if let Some(i) = position {
            return match kind {
                TyKind::Tuple(_) | TyKind::Dynamic | TyKind::Open | TyKind::Caught(_) => {
                    Selector::Item(i)
                }
                TyKind::Union(_) if self.type_may_be_array(ty) => Selector::Item(i),
                TyKind::Array(_) | TyKind::Cell { .. } => Selector::Element,
                _ => Selector::Field(self.types.intern_name(&i.to_string())),
            };
        }
        match key {
            hir_compat::MemberKey::Named(name, _) => Selector::Field(self.types.intern_name(name)),
            hir_compat::MemberKey::Computed(expr, _)
                if self.is_index(self.operand(expr).ty)
                    && matches!(
                        kind,
                        TyKind::Tuple(_) | TyKind::Array(_) | TyKind::Cell { .. }
                    ) =>
            {
                Selector::Element
            }
            hir_compat::MemberKey::Computed(..)
                if matches!(kind, TyKind::Object { .. } | TyKind::ClassInst(_)) =>
            {
                Selector::Index
            }
            hir_compat::MemberKey::Computed(..) => Selector::Any,
        }
    }

    pub(super) fn spread_element(&mut self, site: Site, source: &Expr) -> Value {
        let from = self.operand(source);
        let origin = self.iterator_item(site, from, None);
        let ty = self.types.listed(from.ty).unwrap_or(Ty::BOTTOM);
        Value { ty, origin }
    }

    fn stored_items(&mut self, owner: InstanceId, base: Provenance, items: &[Expr], tuple: bool) {
        for (i, item) in items.iter().enumerate() {
            let key = if tuple {
                Selector::Item(i)
            } else {
                Selector::Element
            };
            self.store(owner, base, key, self.operand(item));
        }
    }

    fn copy_fields(&mut self, site: Site, to: Provenance, from: Value, exclude: &[String]) {
        let Some(props) = self.object_props_of(from.ty) else {
            let origin = self.load(site, from.origin, Selector::Any);
            self.store(site.owner, to, Selector::Any, Value::dynamic(origin));
            return;
        };
        for prop in props {
            if exclude.iter().any(|k| k == self.types.name_str(prop.name)) {
                continue;
            }
            let key = Selector::Field(prop.name);
            let origin = self.load(site, from.origin, key);
            self.store(
                site.owner,
                to,
                key,
                Value {
                    ty: prop.ty,
                    origin,
                },
            );
        }
    }

    pub(in crate::engine::solve) fn constrain_record(
        &mut self,
        reader: InstanceId,
        origins: Provenance,
        view: Ty,
    ) {
        if origins.members() == Members::Empty {
            return;
        }
        self.constrain_fields(reader, origins, view, &mut Vec::new());
    }

    fn constrain_fields(
        &mut self,
        reader: InstanceId,
        origins: Provenance,
        view: Ty,
        seen: &mut Vec<(OriginId, Ty)>,
    ) {
        let view = self.types.strip_nullish(view).0;
        let layout = match self.types.kind(view) {
            array @ TyKind::Array(_) => array,
            _ => {
                let Some(props) = self.structural_record(view) else {
                    return;
                };
                TyKind::Object { props, index: None }
            }
        };
        self.for_origins(origins, |solver, id| {
            let object = &solver.facts.origins.objects[id];
            if !matches!(object.name, Origin::Alloc(_))
                || matches!(
                    solver.allocation_site(id),
                    Some(SiteResolution::ClassNew(_))
                )
                || seen.contains(&(id, view))
            {
                return;
            }
            seen.push((id, view));
            solver.subscriptions.read(reader, Fact::Origin(id));
            let mut rows = object.slots;
            while let Some(row) = rows {
                let Projection { key, slot, next } = solver.facts.origins.slots[row];
                rows = next;
                let target = match (key, layout) {
                    (Selector::Field(name), TyKind::Object { props, .. }) => {
                        let Some(field) = solver
                            .types
                            .object_slice(props)
                            .iter()
                            .find(|f| f.name == name)
                        else {
                            continue;
                        };
                        field.ty
                    }
                    (Selector::Element | Selector::Item(_), TyKind::Array(element)) => element,
                    _ => continue,
                };
                let actual = solver.read_loc(slot, reader);
                if target == actual || actual == Ty::BOTTOM {
                    continue;
                }
                let children = solver.facts.values[slot].origin;
                if children.members() != Members::Empty {
                    solver.constrain_fields(reader, children, target, seen);
                } else if matches!(key, Selector::Field(_))
                    && matches!(solver.types.kind(target), TyKind::Union(_))
                    && (solver.types.is_nullish_only(actual) || !solver.types.may_reference(target))
                    && solver.types.accepts(target, actual)
                {
                    solver.write_loc(slot, target);
                }
            }
        });
    }

    pub(in crate::engine::solve) fn has_property(
        &mut self,
        reader: InstanceId,
        objects: Provenance,
        probe: Probe,
    ) -> bool {
        // A field read needs proof of absence. An implicit call only needs
        // substitution when a known method can contribute a reference.
        let (key, opaque) = match probe {
            Probe::Field(name) => (Selector::Field(name), true),
            Probe::Iterator => (self.symbol_selector("iterator"), false),
        };
        let mut present = opaque && (objects.is_open() || objects == Provenance::EMPTY);
        self.for_origins(objects, |solver, base| {
            if present {
                return;
            }
            if solver.inherited_methods(reader, base, key) != Provenance::Pending {
                present = true;
                return;
            }
            let object = &solver.facts.origins.objects[base];
            solver.subscriptions.read(reader, Fact::Origin(base));
            present = opaque && object.visibility.exposed()
                || solver
                    .facts
                    .origins
                    .entries(object.slots)
                    .any(|p| key.overlaps(p.key) && (opaque || p.key != Selector::Any));
            if !present && !matches!(object.name, Origin::Alloc(_)) {
                let slot = solver
                    .facts
                    .slot(Target::Named(base), Selector::Lookup(probe));
                present = solver.read_loc(slot, reader) != Ty::BOTTOM;
            }
        });
        present
    }

    pub(super) fn field_layout(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        key: Selector,
        initial: Ty,
    ) -> Ty {
        self.facts
            .projections(&mut self.subscriptions, reader, base, key)
            // An untyped clobber kills the proof. Only indexed and named
            // writes prescribe storage for a particular record.
            .filter(|(stored, _)| *stored != Selector::Any)
            .fold(initial, |layout, (_, value)| {
                if Selector::COLLECTION.contains(&key)
                    && self.types.may_reference(layout)
                    && !self.types.same_shape(layout, value.ty, true)
                {
                    Ty::DYNAMIC
                } else {
                    self.types.field_storage(layout, value.ty)
                }
            })
    }

    pub(in crate::engine::solve) fn projected_fields<'a>(
        &mut self,
        fields: impl IntoIterator<Item = (Selector, &'a mut Ty)>,
    ) {
        if let Some((reader, Some(expr))) = self.active_site {
            let site = Site::new(reader, Operation::Expression(expr));
            let base = self.facts.intern(Origin::Alloc(site));
            for (key, ty) in fields {
                *ty = self.field_layout(reader, base, key, *ty);
            }
        }
    }

    pub(in crate::engine::solve) fn closed_object(&mut self, mut props: Vec<ObjectProp>) -> Ty {
        self.projected_fields(
            props
                .iter_mut()
                .map(|field| (Selector::Field(field.name), &mut field.ty)),
        );
        self.types.object(&props, None)
    }

    pub(in crate::engine::solve) fn complete_value(
        &mut self,
        owner: InstanceId,
        expr: &'h Expr,
        mut ty: Ty,
    ) -> Value {
        let Some(index) = self.index.expressions.index(expr) else {
            return Value::pending(ty);
        };
        let site = Site::new(owner, Operation::Expression(index));
        let resolution = self.inst_sites[owner]
            .get(index)
            .and_then(|entry| entry.resolution);
        let origin = match self.apply_site(owner, index, resolution, expr, ty) {
            Some(read @ Provenance::Field(..)) => read,
            Some(_) if ty != Ty::BOTTOM && !self.types.may_reference(ty) => Provenance::EMPTY,
            Some(origin) => origin,
            None if ty != Ty::BOTTOM
                && (matches!(expr, Expr::Closure { .. } | Expr::FuncRef(_))
                    || matches!(resolution, Some(SiteResolution::Boxed { .. }))) =>
            {
                self.closure_origin(site, resolution)
            }
            None => self.expression_origin(owner, index, expr, ty),
        };
        if let Provenance::Field(base, name) = origin
            && let TyKind::Union(arms) = self.types.kind(ty)
            && !self.types.may_reference(ty)
            && let Some(scalar) = self.read_scalar(owner, base, name)
            && self.types.ty_slice(arms).contains(&scalar)
        {
            self.inst_sites[owner]
                .entry(index, SiteEntry::default)
                .narrowed = Some(scalar);
            ty = scalar;
        }
        self.constrain_references(origin, ty);
        let value = Value { ty, origin };
        self.operands.insert(index, value);
        value
    }

    fn read_scalar(&mut self, reader: InstanceId, bases: Members, name: NameId) -> Option<Ty> {
        let key = Selector::Field(name);
        let mut scalar = None;
        for base in self.facts.origins.ids(Provenance::Known(bases)) {
            let object = &self.facts.origins.objects[base];
            let SiteResolution::ClassNew(class) = self.allocation_site(base)? else {
                return None;
            };
            let instance = &self.class_insts[class];
            if object.visibility.exposed()
                || instance.mode.reflective()
                || !self.index.class(instance.class).direct_constructor
            {
                return None;
            }
            let mut fields = self
                .facts
                .projections(&mut self.subscriptions, reader, base, key);
            let (field, value) = fields.next()?;
            if field != key || fields.next().is_some() {
                return None;
            }
            let ty = self.types.widened(value.ty);
            if !matches!(ty, Ty::NUMBER | Ty::STRING | Ty::BOOLEAN | Ty::BIGINT)
                || scalar.is_some_and(|seen| seen != ty)
            {
                return None;
            }
            scalar = Some(ty);
        }
        scalar
    }

    pub(in crate::engine::solve) fn constrain_references(&mut self, origin: Provenance, view: Ty) {
        if !matches!(
            self.types.kind(view),
            TyKind::Array(_) | TyKind::Cell { .. }
        ) {
            return;
        }
        self.for_origins(origin, |solver, id| {
            if let Some(layout) = solver.allocation_layout(id) {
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
        self.store(owner, base.origin, key, value);
    }

    pub(in crate::engine::solve) fn define_member(
        &mut self,
        owner: InstanceId,
        object: &Expr,
        key: hir_compat::MemberKey<'_>,
        value: Value,
    ) {
        let base = self.operand(object);
        // Delete and DefineOwnProperty affect an own slot even if the
        // receiver's dynamic assignment could dispatch to a setter.
        let key = match self.selector(base.ty, key) {
            Selector::Any => Selector::Index,
            key => key,
        };
        self.store_member(owner, base, key, value);
    }

    fn expression_origin(
        &mut self,
        reader: InstanceId,
        index: ExprIdx,
        expr: &'h Expr,
        ty: Ty,
    ) -> Provenance {
        let site = Site::new(reader, Operation::Expression(index));
        if hir_compat::global_receiver(expr) {
            return self.facts.input(reader, Port::Global);
        }
        if let Expr::StaticFieldSet { value, .. } = expr {
            return self.operand(value).origin;
        }
        if let Some((local, _)) = self.index.expressions.static_field(expr) {
            return self.binding_origin(site, local);
        }
        if let Some(reference) = hir_compat::Reference::of(expr) {
            if matches!(reference.access, hir_compat::Access::Read)
                && let Some((local, _)) = self.index.expressions.static_field(reference.object)
            {
                return self.binding_origin(site, local);
            }
            let stored = match reference.access {
                hir_compat::Access::Assign(rhs) => Some(self.operand(rhs)),
                hir_compat::Access::Update { .. } => Some(Value::scalar(ty)),
                _ => None,
            };
            if let Some(value) = stored {
                let base = self.operand(reference.object);
                let key = self.selector(base.ty, reference.key);
                self.store_member(reader, base, key, value);
                return value.origin;
            }
        }
        match expr {
            Expr::ArrayPush {
                array_id, value, ..
            } => {
                let base = self.local_origin(site, *array_id);
                self.store(reader, base, Selector::Element, self.operand(value));
            }
            Expr::ArrayPushSpread { array_id, source } => {
                let base = self.local_origin(site, *array_id);
                let value = self.spread_element(site, source);
                self.store(reader, base, Selector::Element, value);
            }
            _ => {}
        }
        if let Expr::Call { callee, args, .. } = expr
            && let Some(call) = hir_compat::runtime_call(callee, args)
        {
            use hir_compat::RuntimeCall::*;
            use perry_mir::Intrinsic as Op;
            match call {
                Literal(hir_compat::LiteralOp::Data, [object, key, value]) => {
                    let base = self.operand(object);
                    let key = self.selector(Ty::DYNAMIC, hir_compat::MemberKey::computed(key, 0));
                    self.store(reader, base.origin, key, self.operand(value));
                    return Provenance::EMPTY;
                }
                Literal(hir_compat::LiteralOp::Spread, [object, source]) => {
                    self.copy_fields(site, self.operand(object).origin, self.operand(source), &[]);
                    return Provenance::EMPTY;
                }
                CopyArraySlots(first, rest) => {
                    let dest = self.facts.allocation(site);
                    for item in std::iter::once(first).chain(rest) {
                        let value = self.spread_element(site, item);
                        self.store(reader, dest, Selector::Element, value);
                    }
                    return dest;
                }
                Iterator(source, view) => {
                    let iterator = self.facts.builtin(reader, index, view.home());
                    let source = self.operand(source);
                    if matches!(view, perry_mir::iteration::IteratorView::Array(_)) {
                        self.store(
                            reader,
                            iterator,
                            Selector::Iterated,
                            Value::dynamic(source.origin),
                        );
                    }
                    let item = self.iterator_item(site, source, Some(view));
                    self.store(reader, iterator, Selector::Element, Value::dynamic(item));
                    return iterator;
                }
                MapStorage(rows) => {
                    let dest = self.facts.allocation(site);
                    let row = self.load(site, self.operand(rows).origin, Selector::Element);
                    for (i, key) in Selector::COLLECTION.into_iter().enumerate() {
                        let origin = self.load(site, row, Selector::Item(i));
                        self.store(reader, dest, key, Value::dynamic(origin));
                    }
                    return dest;
                }
                Intrinsic(Op::JsonBind, [function, args, ..]) => {
                    let bound = self
                        .facts
                        .allocation(Site::new(reader, Operation::Bound(index)));
                    let function = self.operand(function).origin;
                    let args = self.operand(args).origin;
                    let receiver = self.load(site, args, Selector::Item(0));
                    let prefix = self.load(site, args, Selector::Element);
                    for (key, source) in [
                        (Selector::BoundTarget, function),
                        (Selector::This, receiver),
                        (Selector::Prefix, prefix),
                    ] {
                        let prior = self.load(site, function, key);
                        let value = self.facts.origins.join(prior, source);
                        self.store(reader, bound, key, Value::dynamic(value));
                    }
                    return bound;
                }
                Intrinsic(Op::JsonPromiseOrigin, [promise]) => return self.operand(promise).origin,
                Intrinsic(Op::JsonPromiseValue, [promise]) => {
                    return self.load(site, self.operand(promise).origin, Selector::Fulfilled);
                }
                Intrinsic(Op::JsonIterBegin, [iterator]) => {
                    return self.load(site, self.operand(iterator).origin, Selector::Iterated);
                }
                Intrinsic(Op::JsonCollectionIterNext, [iterator, ..]) => {
                    let value = self.load(site, self.operand(iterator).origin, Selector::Element);
                    return self.iteration_result(site, Value::dynamic(value));
                }
                Intrinsic(Op::NewCollectionEntry | Op::CollectionSlot, _) => {
                    return Provenance::EMPTY;
                }
                _ => {}
            }
        }
        if ty == Ty::BOTTOM {
            return Provenance::Pending;
        }
        if !self.types.may_reference(ty) {
            if let Expr::LocalGet(id) = expr {
                if let Some(local) = self.index.local_idx(*id)
                    && self.index.locals.rows[local].owner == self.instances[reader].template
                    && !self.index.locals.rows[local]
                        .flags
                        .contains(LocalFlags::WRITTEN_FROM_CLOSURE)
                    && let Some(loc) = self.local_location(reader, local)
                    && let origin @ (Provenance::Field(..) | Provenance::Parameter(_)) =
                        self.subscribed_value(reader, loc).origin
                {
                    return origin;
                }
                return Provenance::EMPTY;
            }
            if let Some((object, hir_compat::MemberKey::Named(name, _))) = hir_compat::member(expr)
            {
                let base = self.operand(object);
                if let TyKind::ClassInst(class) = self.types.kind(base.ty)
                    && self
                        .index
                        .class(self.class_insts[class].class)
                        .direct_constructor
                    && self.class_field_loc(class, name).is_some()
                {
                    return Provenance::field(base.origin, self.types.intern_name(name));
                }
            }
            return Provenance::EMPTY;
        }
        if let Some(record) = self.index.locals.expression(expr) {
            use hir_compat::RecordExpr::*;
            return match record {
                Value(value) | Payload(_, value) | RequireObject(value) | RestAppend(value, _) => {
                    self.operand(value).origin
                }
                _ => Provenance::EMPTY,
            };
        }
        if let Some((object, key)) = hir_compat::member(expr) {
            let base = self.operand(object);
            if key.iterated() && !self.type_may_be_array(base.ty) {
                return self.iterator_item(site, base, None);
            }
            let key = self.selector(base.ty, key);
            return self.load(site, base.origin, key);
        }
        if let Some(fields) =
            hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        {
            let origin = self.facts.allocation(site);
            for (name, value) in fields {
                let key = Selector::Field(self.types.intern_name(name));
                self.store(reader, origin, key, self.operand(value));
            }
            return origin;
        }
        match expr {
            Expr::LocalGet(id) => self.local_origin(site, *id),
            Expr::This => self.receiver_origin(reader),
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
                .join(self.operand(a).origin, self.operand(b).origin),
            Expr::LocalSet(_, body)
            | Expr::ScopedTemp { body, .. }
            | Expr::ObjectSeal(body)
            | Expr::ObjectFreeze(body)
            | Expr::ObjectPreventExtensions(body) => self.operand(body).origin,
            Expr::Sequence(parts) => {
                if let Some(items) = hir_compat::const_tuple(parts) {
                    let base = self.facts.allocation(site);
                    self.stored_items(reader, base, items, true);
                    base
                } else {
                    parts
                        .last()
                        .map_or(Provenance::EMPTY, |last| self.operand(last).origin)
                }
            }
            Expr::Array(items, _) => {
                let base = self.facts.allocation(site);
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
                let base = self.facts.allocation(site);
                for item in items {
                    let value = match item {
                        ArrayElement::Expr(e) => self.operand(e),
                        ArrayElement::Hole => Value::scalar(Ty::VOID),
                        ArrayElement::Spread(e) => self.spread_element(site, e),
                    };
                    self.store(reader, base, Selector::Element, value);
                }
                base
            }
            Expr::ObjectSpread { parts } => {
                let base = self.facts.allocation(site);
                for part in parts {
                    let value = self.operand(part.value());
                    if let Some(name) = hir_compat::static_property(part) {
                        let key = Selector::Field(self.types.intern_name(name));
                        self.store(reader, base, key, value);
                    } else if let perry_hir::ir::ObjectPart::Computed { key, .. } = part {
                        let key = self.selector(ty, hir_compat::MemberKey::computed(key, 0));
                        self.store(reader, base, key, value);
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
                let base = self.facts.allocation(site);
                self.copy_fields(site, base, self.operand(object), exclude_keys);
                base
            }
            Expr::New { args, .. } if self.types.array_storage_loc(ty).is_some() => {
                let base = self.facts.allocation(site);
                if !matches!(args.as_slice(), [item] if matches!(self.types.widened(self.operand(item).ty), Ty::NUMBER | Ty::INT32))
                {
                    self.stored_items(reader, base, args, false);
                }
                base
            }
            Expr::ObjectCreate(proto, None) if matches!(proto.as_ref(), Expr::Null) => {
                self.facts.allocation(site)
            }
            Expr::Object(_) | Expr::New { .. } => self.facts.allocation(site),
            _ => Provenance::UNKNOWN,
        }
    }
}
