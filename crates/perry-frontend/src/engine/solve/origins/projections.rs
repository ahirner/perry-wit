//! Reads follow explicit prototype links. Copies and writes use only the receiver's slots.
use super::*;

fn member_part(kind: MemberKind) -> Part {
    match kind {
        MemberKind::Method => Data,
        MemberKind::Getter => Getter,
        MemberKind::Setter => Setter,
    }
}

impl Property {
    pub(in crate::engine::solve) fn symbol(types: &mut TypeTable, expr: &Expr) -> Self {
        match expr.known_symbol() {
            Some(name) => Property::Symbol(types.intern_name(&name)),
            None => Property::AnySymbol,
        }
    }
}

impl Solver<'_, '_> {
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

    fn static_prototype_class(&self, id: OriginId) -> Option<(ClassId, ClassHome)> {
        let Origin::Input(_, Port::Class(class, home)) = self.facts.origins.objects[id].name else {
            return None;
        };
        Some((self.index.class(class).parent?, home))
    }

    fn static_prototype(&mut self, reader: InstanceId, id: OriginId) -> Option<Provenance> {
        let (parent, home) = self.static_prototype_class(id)?;
        Some(self.facts.input(reader, Port::Class(parent, home)))
    }

    pub(super) fn lookup_chain(&mut self, reader: InstanceId, bases: Provenance) -> Provenance {
        let subscriptions = &mut self.facts.subscriptions;
        let dynamic = subscriptions.project(reader, Fact::Prototypes(reader)) != Delivery::Never;
        if !dynamic {
            if !self.index.has_class_inheritance {
                return bases;
            }
            match bases.members() {
                Members::Empty => return bases,
                Members::One(id) if self.static_prototype_class(id).is_none() => return bases,
                _ => {}
            }
        }
        if let Some(chain) = self
            .facts
            .subscriptions
            .read_cache(reader)
            .get(&bases)
            .and_then(|s| s.chain)
        {
            return chain;
        }
        let mut parents = Vec::new();
        let mut next = 0;
        let mut current = bases;
        loop {
            let mut targets = current.targets(reader);
            while let Some(target) = targets.next(&self.facts.origins) {
                if let Target::Named(id) = target
                    && let Some(parent) = self.static_prototype(reader, id)
                    && parent != bases
                    && !parents.contains(&parent)
                {
                    parents.push(parent);
                }
                if dynamic {
                    let (_, values) =
                        self.facts
                            .projections(self.types, reader, target, Selector::Prototype);
                    for (_, parent) in values {
                        if parent.origin != bases && !parents.contains(&parent.origin) {
                            parents.push(parent.origin);
                        }
                    }
                }
            }
            let Some(&prototype) = parents.get(next) else {
                break;
            };
            current = prototype;
            next += 1;
        }
        let chain = if parents.is_empty() {
            bases
        } else {
            parents.push(bases);
            self.facts.origins.union(&parents)
        };
        self.facts
            .subscriptions
            .cache
            .entry(bases)
            .or_default()
            .chain = Some(chain);
        chain
    }

    pub(super) fn load_site_override(&self, reader: InstanceId, bases: Members) -> Option<Site> {
        let Members::One(id) = bases else {
            return None;
        };
        match self.facts.origins.objects[id].name {
            // A single property copy can call several getters.
            Origin::Invoke(call) => Some(Site::new(reader, Operation::Invocation(call))),
            // Repeated reads share the binding until substitution supplies its call context.
            Origin::Input(_, Port::Binding(local)) => {
                Some(Site::new(reader, Operation::Binding(local)))
            }
            Origin::Load(source, Selector::Capture(local), _)
                if source == Site::new(reader, Operation::Binding(local)) =>
            {
                Some(source)
            }
            _ => None,
        }
    }

    pub(super) fn load(&mut self, site: Site, bases: Provenance, key: Selector) -> Provenance {
        let reader = site.owner;
        let (data, bases) = self.read_projection(reader, bases, key);
        if bases == Members::Empty {
            return data;
        }
        let site = self.load_site_override(reader, bases).unwrap_or(site);
        let load = self.facts.intern(Origin::Load(site, key, bases));
        self.facts.origins.join(data, Provenance::one(load))
    }

    pub(in crate::engine::solve) fn read_projection(
        &mut self,
        reader: InstanceId,
        bases: Provenance,
        key: Selector,
    ) -> (Provenance, Members) {
        let receiver = bases;
        let cache = self.facts.subscriptions.read_cache(reader);
        if let Some(&read) = cache.get(&bases).and_then(|row| row.projections.get(&key)) {
            return read;
        }
        let bases = if matches!(key, Member(..)) {
            self.lookup_chain(reader, bases)
        } else {
            bases
        };
        let enumerate = matches!(key, Selector::Enumerated(..));
        let property = matches!(
            key,
            Member(..)
                | Selector::Own(..)
                | Selector::Enumerated(..)
                | Selector::Prototype
                | Selector::CollectionKey
                | Selector::CollectionValue
        );
        let cached = if property {
            self.facts
                .subscriptions
                .cache
                .get(&bases)
                .and_then(|s| s.reads)
        } else {
            None
        };
        if enumerate
            && let Some(inventory::PropertyReads {
                deferred,
                missing: Some(origin),
                ..
            }) = cached
        {
            return (origin, deferred);
        }
        let mut sources = smallvec::SmallVec::<[Provenance; 3]>::new();
        let mut pending = smallvec::SmallVec::<[Provenance; 3]>::new();
        let mut fields = FxHashMap::<_, Vec<Provenance>>::default();
        // Only a caller can supply a deferred projection. The module has none.
        let defer = self.facts.origins.module != Some(reader) && cached.is_none();
        if bases.is_open() {
            sources.push(Provenance::UNKNOWN);
        }
        let mut full = defer;
        let mut empty = property;
        let mut targets = if cached.is_some_and(|r| r.empty) {
            Provenance::Pending
        } else {
            bases
        }
        .targets(reader);
        while let Some(target) = targets.next(&self.facts.origins) {
            empty = empty && self.facts.origins.head(target).is_none();
            let (delivery, rows) = self.facts.projections(self.types, reader, target, key);
            for (field, value) in rows {
                if enumerate && let Member(part, name) = field {
                    let mut include = |k| {
                        fields
                            .entry(Selector::Enumerated(part, k))
                            .or_default()
                            .push(value.origin)
                    };
                    include(name);
                    let fallback = name.unresolved();
                    if fallback != name {
                        include(fallback);
                    }
                } else {
                    sources.push(value.origin);
                }
            }
            let Target::Named(id) = target else { continue };
            if !defer {
                continue;
            }
            let object = &self.facts.origins.objects[id];
            let needs_caller = match (key, object.name) {
                (Selector::Sent, _) => true,
                (_, Origin::Invoke(call)) => {
                    let loc = self.facts.origins.calls.row_at(call).1.deferred;
                    self.facts.subscriptions.project(reader, Fact::Storage(loc));
                    self.facts.values[loc].origin.members() != Members::Empty
                }
                _ if property => object.accepts_caller_properties(delivery),
                (Selector::Capture(local), Origin::Alloc(_)) => {
                    self.index.locals.rows[local].rebinding == Rebinding::External
                }
                (_, Origin::Alloc(_)) => false,
                _ => true,
            };
            if needs_caller {
                pending.push(Provenance::one(id));
            } else {
                full = false;
            }
        }
        if let Member(..) = key {
            self.inherited_methods(reader, bases, key, |solver, arm| {
                sources.push(solver.facts.input(reader, Port::Function(arm)));
            });
        } else if key == Selector::Prototype && self.index.has_class_inheritance {
            self.for_origins(bases, |solver, id| {
                if let Some(parent) = solver.static_prototype(reader, id) {
                    sources.push(parent);
                }
            });
        }
        let later = cached.map_or_else(
            || {
                if full {
                    bases.members()
                } else {
                    self.facts.origins.union(&pending).members()
                }
            },
            |r| r.deferred,
        );
        let read = (self.facts.origins.union(&sources), later);
        let cache = &mut self.facts.subscriptions.cache;
        if enumerate || (property && defer && matches!(bases.members(), Members::Set(_))) {
            cache.entry(bases).or_default().reads = Some(inventory::PropertyReads {
                empty,
                deferred: later,
                missing: enumerate.then_some(read.0),
            });
        }
        let projections = &mut cache.entry(receiver).or_default().projections;
        if enumerate {
            for (name, values) in fields {
                let origin = self.facts.origins.union(values.iter().chain(&sources));
                projections.insert(name, (origin, later));
            }
            return projections.get(&key).copied().unwrap_or(read);
        }
        projections.insert(key, read);
        read
    }

    pub(super) fn class_origin(
        &mut self,
        reader: InstanceId,
        class: ClassId,
        home: ClassHome,
    ) -> Provenance {
        self.facts.input(reader, Port::Class(class, home))
    }

    pub(super) fn static_key(&mut self, class: ClassId, key: hir_compat::FieldKey<'_>) -> Property {
        use hir_compat::FieldKey::*;
        match key {
            Public(name) | Capture(name) => Property::Field(self.types.intern_name(name)),
            Private(name) => Property::Field(
                self.types
                    .intern_name(&perry_hir::private_names::private_value_key(class.0, name)),
            ),
            Computed(_) => Property::Index,
        }
    }

    fn origin_class(&self, base: OriginId) -> Option<(ClassId, ClassHome)> {
        Some(match self.facts.origins.objects[base].name {
            Origin::Input(_, Port::Class(id, home)) => (id, home),
            Origin::Alloc(_) => match self.allocation_site(base)? {
                SiteResolution::ClassValue(id, _) => {
                    (self.class_insts[id].class, ClassHome::Constructor)
                }
                SiteResolution::ClassNew(id) => (self.class_insts[id].class, ClassHome::Prototype),
                _ => return None,
            },
            _ => return None,
        })
    }

    /// Whether calls on `value` may resolve to a built-in before its prototype is read.
    pub(super) fn may_resolve_natively(&self, value: Value) -> bool {
        let Provenance::Known(objects) = value.origin else {
            return self.type_resolves_natively(value.ty);
        };
        let mut ids = objects.walk();
        while let Some(id) = ids.next(&self.facts.origins.sets) {
            let class = match self.facts.origins.objects[id].name {
                Origin::Input(owner, Port::Receiver) => self.instances[owner]
                    .receiver
                    .and_then(Receiver::class)
                    .map(|id| self.class_insts[id].class),
                _ => self
                    .origin_class(id)
                    .filter(|&(_, home)| home == ClassHome::Prototype)
                    .map(|(class, _)| class),
            };
            if class.map_or_else(
                || self.type_resolves_natively(value.ty),
                |class| self.class_resolves_natively(class),
            ) {
                return true;
            }
        }
        false
    }

    fn type_resolves_natively(&self, ty: Ty) -> bool {
        self.types
            .alternatives(&ty)
            .iter()
            .any(|&member| match self.types.kind(member) {
                TyKind::ClassInst(id) => self.class_resolves_natively(self.class_insts[id].class),
                _ => self.types.builtin_test(self.ctx, member, |_| true) != Some(false),
            })
    }

    /// Error methods are always looked up on the object.
    fn class_resolves_natively(&self, class: ClassId) -> bool {
        self.extends_builtin(class)
            && self.index.ancestry(class).last().is_some_and(|root| {
                let declaration = self.index.class(root).declaration;
                let parent = match declaration.extends_expr.as_deref() {
                    Some(parent) => hir_compat::global_name(parent),
                    None => declaration.extends_name.as_deref(),
                };
                parent.map(Home::prototype) != Some(&[Home::ErrorPrototype])
            })
    }

    pub(super) fn class_properties(
        &mut self,
        base: OriginId,
        mut visit: impl FnMut(&mut Self, Part, Property, TemplateId),
    ) {
        let Some((class, home)) = self.origin_class(base) else {
            return;
        };
        let mut owners = FxHashMap::default();
        for owner in self.index.ancestry(class) {
            for &(member, template) in &self.index.class(owner).members {
                if member.home != home || member.private() {
                    continue;
                }
                if self.index.class(class).parent.is_some()
                    && *owners.entry(member.name).or_insert(owner) != owner
                {
                    continue;
                }
                let key = Property::Field(self.types.intern_name(member.name));
                visit(self, member_part(member.kind), key, template);
            }
        }
    }

    fn inherited_class_methods(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        part_filter: Option<Part>,
        prop: Property,
        visit: &mut impl FnMut(&mut Self, BoxedId),
    ) {
        let mut report = |solver: &mut Self, part: Part, template: TemplateId| {
            if part_filter.is_none_or(|wanted| wanted == part) {
                solver
                    .facts
                    .subscriptions
                    .project(reader, Fact::Flag(Flag::Dynamic(template)));
                if let Some(arm) = solver.template_uses[template].arm {
                    visit(solver, arm);
                }
            }
        };
        match prop {
            Property::Field(name) => {
                let Some((class, home)) = self.origin_class(base) else {
                    return;
                };
                for (kind, template) in
                    self.index
                        .class_members(class, home, self.types.name_str(name))
                {
                    report(self, member_part(kind), template);
                }
            }
            Property::Symbol(_) | Property::AnySymbol => {}
            _ => self.class_properties(base, |solver, part, key, template| {
                if prop.overlaps(key, solver.types) {
                    report(solver, part, template);
                }
            }),
        }
    }

    fn inherited_builtin_methods(
        &mut self,
        reader: InstanceId,
        homes: Homes,
        prop: Property,
        visit: &mut impl FnMut(&mut Self, BoxedId),
    ) {
        let mut observe = |solver: &mut Self, entry: crate::engine::boundary::BuiltinEntry| {
            if !entry.is_data && homes.intersects(Homes::of(&[entry.home])) {
                solver.facts.reach(Homes::of(entry.home.chain()));
                solver
                    .facts
                    .subscriptions
                    .project(reader, Fact::Flag(Flag::Dynamic(entry.template)));
                if let Some(arm) = solver.template_uses[entry.template].arm {
                    visit(solver, arm);
                }
            }
        };
        match prop {
            Property::Field(name) => {
                if let Some(entries) = self.index.builtins_by_name.get(self.types.name_str(name)) {
                    for &entry in entries {
                        if matches!(entry.key, BuiltinKey::Name(_)) {
                            observe(self, entry);
                        }
                    }
                }
            }
            Property::Symbol(sym_id) => {
                for &(id, entry) in &self.index.symbol_builtins {
                    if id == Some(sym_id) && matches!(entry.key, BuiltinKey::Symbol(_)) {
                        observe(self, entry);
                    }
                }
            }
            Property::AnySymbol => {
                for &(_, entry) in &self.index.symbol_builtins {
                    if matches!(entry.key, BuiltinKey::Symbol(_)) {
                        observe(self, entry);
                    }
                }
            }
            Property::Item(pos) => {
                for &(item, entry) in &self.index.numeric_builtins {
                    if item == Some(pos) {
                        observe(self, entry);
                    }
                }
            }
            Property::Element => {
                for &(_, entry) in &self.index.numeric_builtins {
                    observe(self, entry);
                }
            }
            Property::Index => {
                for home in homes.iter() {
                    for &entry in &self.index.builtins_by_home[home as usize] {
                        if matches!(entry.key, BuiltinKey::Name(_)) {
                            observe(self, entry);
                        }
                    }
                }
            }
            Property::Any | Property::Argument(_) => {
                for home in homes.iter() {
                    for &entry in &self.index.builtins_by_home[home as usize] {
                        if matches!(entry.key, BuiltinKey::Name(_) | BuiltinKey::Symbol(_)) {
                            observe(self, entry);
                        }
                    }
                }
            }
        }
    }

    fn inherited_methods(
        &mut self,
        reader: InstanceId,
        objects: Provenance,
        key: Selector,
        mut visit: impl FnMut(&mut Self, BoxedId),
    ) {
        let (part_filter, prop) = match key {
            Member(part, prop) => (Some(part), prop),
            Selector::Has(prop) => (None, prop),
            _ => return,
        };
        let mut homes = Homes::default();
        self.for_origins(objects, |solver, base| {
            solver.inherited_class_methods(reader, base, part_filter, prop, &mut visit);
            if !matches!(key, Member(Data, _) | Selector::Has(_)) {
                return;
            }
            let chain = match solver.facts.origins.objects[base].name {
                Origin::Load(_, Member(Data, Property::Field(name)), Members::One(id))
                    if matches!(
                        solver.facts.origins.objects[id].name,
                        Origin::Input(_, Port::Global)
                    ) =>
                {
                    Home::statics(solver.types.name_str(name))
                }
                Origin::Input(_, Port::Function(code)) => solver
                    .builtin_row(code)
                    .filter(|row| row.home == Home::Global)
                    .map_or(&[][..], |row| Home::statics(row.key.name())),
                Origin::Alloc(Site {
                    operation: Operation::Builtin(home, _),
                    ..
                }) => home.chain(),
                _ => return,
            };
            homes.insert(Homes::of(chain));
        });
        if homes != Homes::default() {
            self.inherited_builtin_methods(reader, homes, prop, &mut visit);
        }
    }

    pub(in crate::engine::solve) fn scalar_key(&mut self, ty: Ty) -> Option<Property> {
        use activation::Key;
        match self.key(ty) {
            Key::Name(name) => Some(Property::Field(self.types.intern_name(name.get(self.ctx)))),
            _ if ty == Ty::SYMBOL => Some(Property::AnySymbol),
            _ => None,
        }
    }

    pub(super) fn property_key(
        &mut self,
        site: Site,
        receiver: Ty,
        key: hir_compat::MemberKey<'_>,
    ) -> Option<Property> {
        use hir_compat::MemberKey::*;
        let receiver = self.types.strip_nullish(receiver).0;
        let kind = self.types.kind(receiver);
        let indexed = matches!(kind, TyKind::Object { index: Some(_), .. });
        let named = matches!(kind, TyKind::Object { .. } | TyKind::ClassInst(_));
        let sequence = matches!(kind, TyKind::Array(_) | TyKind::Cell { .. });
        let position = match key {
            Named(name, _) => {
                if indexed {
                    return Some(Property::Index);
                }
                match perry_mir::array_index(name.as_bytes()) {
                    Some(i) => i as usize,
                    None => return Some(Property::Field(self.types.intern_name(name))),
                }
            }
            Computed(expr, _) => {
                if matches!(expr, Expr::WellKnownSymbol(_) | Expr::SymbolFor(_)) {
                    return Some(Property::symbol(self.types, expr));
                }
                let value = self.input_at(site, expr);
                if let Some(key) = self.scalar_key(value.ty) {
                    return Some(key);
                }
                match hir_compat::tuple_position(expr) {
                    Some(i) if !indexed => i,
                    _ => return value.computed_key(kind, self.is_index(value.ty)),
                }
            }
        };
        Some(if sequence {
            Property::Element
        } else if named {
            Property::Field(self.types.intern_name(&position.to_string()))
        } else {
            Property::item(position)
        })
    }

    pub(in crate::engine::solve) fn has_property(
        &mut self,
        reader: InstanceId,
        objects: Provenance,
        probe: Probe,
    ) -> bool {
        self.presence(reader, objects, probe).is_some()
    }

    pub(in crate::engine::solve) fn presence(
        &mut self,
        reader: InstanceId,
        objects: Provenance,
        probe: Probe,
    ) -> Option<CallProbe> {
        use CallProbe::*;
        // A field read needs proof of absence. An implicit call only needs
        // substitution when a known method can contribute a reference.
        let key = probe.selector();
        let opaque = matches!(probe, Probe::Field(_) | Probe::Holes);
        let objects = if matches!(probe, Probe::Holes | Probe::Prototype(_)) {
            objects
        } else {
            self.lookup_chain(reader, objects)
        };
        let mut exposed = objects.is_open();
        if opaque && objects.may_be_opaque() {
            return Some(Known);
        }
        let mut symbolic = false;
        let mut answer = None;
        let mut ids = objects.members().walk();
        while let Some(base) = ids.next(&self.facts.origins.sets) {
            if let Probe::Prototype(Property::Field(name)) | Probe::Hiding(name) = probe
                && let Some((class, home)) = self.origin_class(base)
                && self
                    .index
                    .class_members(class, home, self.types.name_str(name))
                    .next()
                    .is_some()
            {
                return Some(Known);
            }
            let (delivery, found) =
                self.facts
                    .presence(self.types, reader, Target::Named(base), key);
            let object = &self.facts.origins.objects[base];
            exposed |= object.visibility.exposed();
            if found.is_some() || opaque && exposed {
                return Some(Known);
            }
            if object.accepts_caller_properties(delivery) {
                symbolic |= !matches!(object.name, Origin::Input(_, Port::Pack(_)));
                let slot = self
                    .facts
                    .slot(Target::Named(base), Selector::Lookup(probe));
                answer = CallProbe::observed(self.facts.read_storage(reader, slot).1).or(answer);
                if answer == Some(Known) {
                    return answer;
                }
            }
        }
        if self.body(reader).misses_changes(exposed, symbolic) {
            let (_, found) = self
                .facts
                .presence(self.types, reader, Target::Residual(reader), key);
            answer = found.or(answer);
        }
        if matches!(probe, Probe::Field(_) | Probe::Method(_)) && answer != Some(Known) {
            self.inherited_methods(reader, objects, key, |_, _| answer = Some(Known));
        }
        answer
    }

    pub(in crate::engine::solve) fn collection_view(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        key: Selector,
        declared: Ty,
    ) -> Ty {
        self.facts.subscriptions.read(reader, Fact::Origin(base));
        if let Some(slot) = self.facts.origins.lookup(base, key) {
            let item = self.subscribed_value(reader, slot).0;
            if self.needs_array_properties(reader, declared, item.origin) {
                return Ty::DYNAMIC;
            }
        }
        declared
    }

    pub(in crate::engine::solve) fn field_layout(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        key: Selector,
        initial: Ty,
    ) -> Ty {
        self.facts
            .field_layout(self.types, reader, base, key, initial)
    }

    pub(in crate::engine::solve) fn projected_fields<'a>(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        fields: impl IntoIterator<Item = (Selector, &'a mut Ty)>,
        project: fn(&mut Self, InstanceId, OriginId, Selector, Ty) -> Ty,
    ) -> Provenance {
        let Some(index) = self.index.expressions.index(expr) else {
            return Provenance::EMPTY;
        };
        let bases = self.at_expression(reader, index, expr, |solver, site| {
            Value::dynamic(solver.facts.allocation(site))
        });
        for (key, ty) in fields {
            self.for_origins(bases, |solver, base| {
                *ty = project(solver, reader, base, key, *ty);
            });
        }
        bases
    }

    // A record's physical layout need not include later own properties.
    pub(in crate::engine::solve) fn copy_shape(
        &mut self,
        reader: InstanceId,
        source: &Expr,
        ty: Ty,
    ) -> Option<Vec<ObjectProp>> {
        let fields = self.object_props_of(ty)?;
        let inspected =
            self.inspect_properties(reader, self.operand(source).origin, Inventory::Own);
        let closed = inspected.keys.iter().all(|&(part, k)| {
            part == Data
                && matches!(k,Property::Field(field) if fields.iter().any(|p|p.name==field))
        });
        closed.then_some(fields)
    }

    fn array_origin(&mut self, owner: InstanceId, expr: &Expr) -> Option<OriginId> {
        let index = self.index.expressions.index(expr)?;
        Some(self.facts.intern(Origin::Alloc(Site::new(
            owner,
            Operation::Expression(index),
        ))))
    }

    pub(in crate::engine::solve) fn member_range(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
    ) -> Range {
        let (Some((object, key)), Some(index)) =
            (hir_compat::member(expr), self.index.expressions.index(expr))
        else {
            return Range::Unknown;
        };
        let base = self.operand(object);
        let site = Site::new(reader, Operation::Expression(index));
        match self.property_key(site, base.ty, key) {
            Some(key) => self.held_range(reader, base.origin, key),
            None => Range::Bottom,
        }
    }

    pub(in crate::engine::solve) fn held_range(
        &mut self,
        reader: InstanceId,
        holders: Provenance,
        field: Property,
    ) -> Range {
        let primitive_length =
            matches!(field, Property::Field(name) if self.types.name_str(name) == "length");
        let mut range = Range::Bottom;
        let mut waiting = vec![holders];
        let mut seen = Vec::new();
        while let Some(holders) = waiting.pop() {
            let members = match holders {
                Provenance::Pending => continue,
                Provenance::Known(members) if members != Members::Empty || !primitive_length => {
                    members
                }
                _ => return Range::Unknown,
            };
            let mut ids = members.walk();
            while let Some(id) = ids.next(&self.facts.origins.sets) {
                if seen.contains(&id) {
                    continue;
                }
                seen.push(id);
                match self.received(reader, id) {
                    Some(passed) => waiting.push(passed),
                    None => {
                        let known = self.stores_only_known_values(id, field);
                        range = range.join(
                            self.facts
                                .supplied_range(self.types, reader, id, field, known),
                        );
                    }
                }
            }
        }
        range
    }

    fn received(&mut self, reader: InstanceId, id: OriginId) -> Option<Provenance> {
        let name = self.facts.origins.objects[id].name;
        if !matches!(
            name,
            Origin::Input(_, Port::Receiver | Port::Parameter(_)) | Origin::Load(..)
        ) {
            return None;
        }
        let owner = self.facts.origins.owner(name);
        if self.body(owner).misses_changes(false, true) {
            return None;
        }
        let loc = self.facts.replacement_location(owner, id);
        Some(self.subscribed_value(reader, loc).0.origin)
    }

    fn stores_only_known_values(&self, id: OriginId, field: Property) -> bool {
        let origins = &self.facts.origins;
        let object = &origins.objects[id];
        let Origin::Alloc(site) = object.name else {
            return false;
        };
        if !matches!(object.visibility, Visibility::Private) {
            return false;
        }
        match self.allocation_site(id) {
            Some(SiteResolution::ClassNew(class)) => {
                let instance = &self.class_insts[class];
                !instance.mode.reflective()
                    && self.index.class(instance.class).direct_constructor
                    && matches!(field, Property::Field(name)
                        if self.class_field_loc(class, self.types.name_str(name)).is_some())
            }
            _ => site
                .expression()
                .is_some_and(|index| origins.literals.contains(index.index())),
        }
    }

    pub(in crate::engine::solve) fn array_object(&mut self, inst: InstanceId, expr: &Expr) -> Ty {
        if let Some(base) = self.array_origin(inst, expr) {
            self.facts.require_properties(base);
        }
        self.record_site(inst, expr, SiteResolution::ResultType(Ty::DYNAMIC));
        Ty::DYNAMIC
    }

    pub(in crate::engine::solve) fn array_reconfigured(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
    ) -> bool {
        self.array_origin(reader, expr).is_some_and(|id| {
            self.facts.property_array(reader, Provenance::one(id))
                || self.facts.origins.objects[id].visibility.exposed()
                    && self
                        .facts
                        .has_source(reader, DynamicSource::ReconfiguredArray)
        })
    }

    pub(in crate::engine::solve) fn closed_object(
        &mut self,
        reader: InstanceId,
        expr: &Expr,
        mut props: Vec<ObjectProp>,
    ) -> Ty {
        let bases = self.projected_fields(
            reader,
            expr,
            props
                .iter_mut()
                .map(|field| (Member(Data, Property::Field(field.name)), &mut field.ty)),
            Self::field_layout,
        );
        if !props.is_empty() {
            let origins = &self.facts.origins;
            if origins
                .ids(bases)
                .any(|base| origins.objects[base].properties == Interest::Ready)
                || origins
                    .ids(bases)
                    .any(|base| origins.objects[base].visibility.exposed())
                    && props.iter().any(|p| {
                        self.facts.modified_at(
                            self.types,
                            reader,
                            Change::Descriptor,
                            Property::Field(p.name),
                        )
                    })
            {
                for field in props {
                    self.make_dynamic(field.ty);
                }
                return Ty::DYNAMIC;
            }
        }
        self.types.object(&props, None)
    }

    pub(in crate::engine::solve) fn overwrites_path<'s>(
        &mut self,
        reader: InstanceId,
        root: LocalId,
        fields: impl Iterator<Item = &'s str>,
        write: Write,
    ) -> bool {
        let Some(local) = self.index.local_idx(root) else {
            return true;
        };
        if self.index.locals.rows[local].owner != self.instances[reader].template {
            return true;
        }
        let Some(loc) = self.local_location(reader, local) else {
            return true;
        };
        let mut path = self.subscribed_value(reader, loc).0.origin;
        for name in fields {
            let Provenance::Known(Members::One(base)) = path else {
                return true;
            };
            let field = Property::Field(self.types.intern_name(name));
            if write.overlaps(base, field, self.types)
                || name == "length" && write.overlaps(base, Property::Element, self.types)
            {
                return true;
            }
            let Some(slot) = self.own_data_slot(reader, base, field) else {
                return true;
            };
            let (value, delivery) = self.subscribed_value(reader, slot);
            if write == Write::Reentry
                && (!matches!(
                    self.facts.origins.objects[base].name,
                    Origin::Alloc(Site {
                        context: None,
                        operation: Operation::Expression(_),
                        ..
                    })
                ) || delivery != Delivery::Never)
            {
                return true;
            }
            path = value.origin;
        }
        false
    }

    fn own_data_slot(
        &mut self,
        reader: InstanceId,
        base: OriginId,
        field: Property,
    ) -> Option<LocId> {
        let delivery = self.facts.subscriptions.read(reader, Fact::Origin(base));
        let object = &self.facts.origins.objects[base];
        if !matches!(object.name, Origin::Alloc(_))
            || delivery.can_change(self.guards.execution)
            || object.visibility.exposed()
            || self.origin_class(base).is_some()
        {
            return None;
        }
        self.facts
            .origins
            .exclusive(self.types, Target::Named(base), field)
    }

    pub(super) fn reaching_value(&mut self, site: Site, expr: &Expr, ty: Ty) -> Option<Value> {
        let (object @ Expr::LocalGet(id), key) = hir_compat::member(expr)? else {
            return None;
        };
        let name = match key {
            hir_compat::MemberKey::Computed(pos, _) => {
                if let Some(i) = hir_compat::tuple_position(pos)
                    && let Provenance::Known(Members::One(base)) =
                        self.input_at(site, object).origin
                    && let Some(slot) = self.own_data_slot(site.owner, base, Property::item(i))
                    && let (value, Delivery::Never) = self.subscribed_value(site.owner, slot)
                {
                    return Some(value);
                }
                if self.guards.presence(expr) != Some(crate::narrowing::Presence::Own) {
                    return None;
                }
                let base = self.input_at(site, object);
                let key = self.property_key(site, base.ty, key)?;
                let origin = self.property_access(site, base.origin, base, key, PropertyOp::Own);
                return Some(Value::new(ty, origin));
            }
            hir_compat::MemberKey::Named(name, _) => name,
        };
        let source = self.guards.stored(*id, name)?;
        let Provenance::Known(Members::One(base)) = self.input_at(site, object).origin else {
            return None;
        };
        let field = Property::Field(self.types.intern_name(name));
        self.own_data_slot(site.owner, base, field)?;
        self.observations.operand(source)
    }

    pub(super) fn member_effect(
        &mut self,
        site: Site,
        base: Value,
        key: Property,
        access: hir_compat::Access,
        ty: Ty,
        index: Option<&Expr>,
    ) -> Provenance {
        let value = match access {
            hir_compat::Access::Read => {
                return self.property_access(site, base.origin, base, key, PropertyOp::Get);
            }
            hir_compat::Access::Assign(expr) => self.input_at(site, expr),
            hir_compat::Access::Update { .. } => {
                self.property_access(site, base.origin, base, key, PropertyOp::Get);
                Value::scalar(ty)
            }
            hir_compat::Access::Delete => {
                self.remove_member(site.owner, base, key);
                return Provenance::EMPTY;
            }
        };
        if (self.type_may_be_array(base.ty) || base.ty == Ty::DYNAMIC) && self.affects_array(key) {
            self.record_holes(site.owner, base.origin);
            let runtime = self.index.in_runtime(self.instances[site.owner].template);
            let sparse = match key {
                Property::Field(name) if self.types.name_str(name) == "length" => {
                    self.may_be_object(value.ty)
                        || self.types.widened(value.ty) == Ty::STRING
                        || !runtime
                            && matches!(access, hir_compat::Access::Assign(expr) if self.sparse_length(expr, value.ty))
                }
                _ => {
                    let position = index
                        .and_then(|expr| self.array_position(expr, self.input_at(site, expr).ty));
                    let dense = index.is_some_and(|expr| self.guards.is_dense_index(expr));
                    let key = match (position, index) {
                        (Some(position), _) => Range::point(position.into()),
                        (None, Some(expr)) => self.input_at(site, expr).range,
                        (None, None) => Range::Unknown,
                    };
                    (position.is_some() || !runtime) && needs_property(dense, key)
                }
            };
            if sparse {
                if base.origin.is_open() && !runtime {
                    self.facts.add_source(DynamicSource::ReconfiguredArray);
                }
                self.sparse_array(site.owner, base.origin);
            }
        }
        self.property_access(site, base.origin, base, key, PropertyOp::Set(value))
    }

    pub(super) fn sparse_array(&mut self, owner: InstanceId, array: Provenance) {
        self.store(
            owner,
            array,
            Selector::Reconfigured(Property::Element),
            Value::scalar(Ty::VOID),
        );
    }

    pub(super) fn record_holes(&mut self, owner: InstanceId, array: Provenance) {
        self.store(
            owner,
            array,
            Selector::Absent(Property::Element),
            Value::scalar(Ty::VOID),
        );
    }

    pub(super) fn remove_member(&mut self, owner: InstanceId, base: Value, key: Property) {
        self.mutate(owner, base, Selector::Absent(key), Value::scalar(Ty::VOID));
    }
}
