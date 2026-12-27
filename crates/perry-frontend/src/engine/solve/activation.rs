//! Built-in function reading, reflective observation, and activation.
use super::*;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct ActivationState {
    homes: Homes,
    boxed_call: bool,
    reads_constructor: bool,
    mutates_dynamic: bool,
    dynamic_epoch: u32,
    observed_epoch: u32,
}

#[derive(Clone, Copy)]
enum KeyQuery<'a> {
    Name(&'a str),
    Symbol(&'a str),
    AllSymbols,
    AllNames,
    Getter(&'a str),
    AllGetters,
    Any,
}

impl KeyQuery<'_> {
    fn matches_name(self, name: &str) -> bool {
        match self {
            Self::Name(wanted) => name == wanted,
            Self::AllNames | Self::Any => true,
            Self::Getter(wanted) => name == "__proto__" && wanted == "__proto__",
            Self::AllGetters => name == "__proto__",
            Self::Symbol(_) | Self::AllSymbols => false,
        }
    }

    fn matches_symbol(self, name: &str) -> bool {
        match self {
            Self::Symbol(wanted) => name == wanted,
            Self::AllSymbols | Self::Any => true,
            _ => false,
        }
    }
}

pub(super) enum Key {
    Number,
    IndexName,
    Name(shapes::TypeName),
    BigInt,
    Other,
    Unknown,
}

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn key(&self, ty: Ty) -> Key {
        match self.types.kind(ty) {
            TyKind::Literal(name) => perry_mir::array_index(name.get(self.ctx).as_bytes())
                .map_or(Key::Name(name), |_| Key::IndexName),
            TyKind::NumberLiteral(_) | TyKind::Number | TyKind::Int32 => Key::Number,
            TyKind::BigInt => Key::BigInt,
            TyKind::Symbol
            | TyKind::Void
            | TyKind::Null
            | TyKind::Never
            | TyKind::Bottom
            | TyKind::Boolean
            | TyKind::BooleanLiteral(_) => Key::Other,
            _ => Key::Unknown,
        }
    }

    /// Whether ToPropertyKey can produce one of these non-indexed built-in names.
    pub(super) fn may_name(&self, key: Ty, matches: impl Fn(&str) -> bool) -> bool {
        self.types
            .alternatives(key)
            .iter()
            .any(|&ty| match self.key(ty) {
                Key::Name(name) => matches(name.get(self.ctx)),
                Key::Unknown => true,
                _ => false,
            })
    }

    pub(super) fn eval_presence(
        &mut self,
        s: &mut EvalState,
        site: &'h Expr,
        object: &'h Expr,
        key: &'h Expr,
    ) -> Result<Ty> {
        let inherited = matches!(site, Expr::In { .. });
        let member = hir_compat::MemberKey::computed(key, 0);
        let (receiver, name) = if inherited {
            let name = self.eval_exact(s, key)?;
            (self.eval_object(s, object, member)?, name)
        } else {
            (
                self.eval_object(s, object, member)?,
                self.eval_exact(s, key)?,
            )
        };
        if self.types.kind(receiver).is_array()
            && matches!(self.key(name), Key::Number)
            && (!inherited || !self.may_inherit_elements(s.inst, object))
        {
            self.record_site(s.inst, site, SiteResolution::NativeSlot);
            return Ok(Ty::BOOLEAN);
        }
        self.clear_site(s.inst, site);
        self.make_dynamic(receiver);
        self.reach_homes(receiver);
        self.observe_reflectively(
            s.inst,
            perry_mir::Intrinsic::JsonHasProperty,
            Some(&[(object, receiver), (key, name)]),
        )?;
        Ok(Ty::BOOLEAN)
    }

    /// Computed access to a property rather than a sequence element or dictionary entry.
    pub(super) fn indexed_property(
        &mut self,
        receiver: Ty,
        position: Option<usize>,
        key: Ty,
    ) -> Option<Ty> {
        if let Some(record) = self.record_shape(receiver) {
            if let Some(n) = position
                && let Some(field) = builtins::property_type(self.types, record, &n.to_string())
            {
                return Some(field);
            }
            self.make_dynamic(record);
            return Some(Ty::DYNAMIC);
        }
        let kind = self.types.kind(receiver);
        let string = matches!(kind, TyKind::String | TyKind::Literal(_));
        let sequence = string || kind.is_array() || kind.typed_array().is_some();
        ((string || self.native_properties(receiver))
            && key != Ty::BOTTOM
            && (!sequence || position.is_none() && !matches!(self.key(key), Key::Number)))
        .then_some(Ty::DYNAMIC)
    }

    pub(super) fn observe_template(
        &mut self,
        template: TemplateId,
        reader: InstanceId,
        observed: MemberRead,
    ) {
        let kind = self.index.view(template).kind;
        let observed = match kind {
            TemplateKind::Builtin(row)
                if observed == MemberRead::Integrity
                    && matches!(row.key, BuiltinKey::Setter(_)) =>
            {
                MemberRead::Exact
            }
            _ => observed,
        };
        let usage = &mut self.template_uses[template];
        let first = usage.reader.is_none();
        if !usage.observe(reader, observed) {
            return;
        }
        self.observed_epoch = self.observed_epoch.wrapping_add(1);
        if first {
            match kind {
                TemplateKind::Builtin(row) if row.data().is_none() => {
                    if usage.arm.is_none()
                        || row.action == crate::engine::boundary::BoxedBuiltin::StringIterator
                    {
                        self.pending_builtins.push(template);
                    }
                }
                TemplateKind::ClassMember(..) if usage.arm.is_none() => {
                    if let Some(&(cid, home)) = self.index.class_member_activation.get(&template) {
                        self.pending_class_methods.push((template, cid, home));
                    }
                }
                _ => {}
            }
        }
    }

    /// Records that `reader` reads the member `name` of a value whose prototype chain reaches
    /// `homes`: the built-in functions under that key there, and the static methods of that name.
    pub(super) fn read_builtins_at(&mut self, reader: InstanceId, homes: Homes, name: &str) {
        self.record_builtin_reads(reader, MemberRead::Exact, true, homes, KeyQuery::Name(name));
    }

    pub(super) fn member_homes(&mut self, ty: Ty) -> Homes {
        if self.record_shape(ty).is_some() {
            return Homes::of(&[Home::ObjectPrototype]);
        }
        let mut homes = Homes::default();
        for &alternative in self.types.alternatives(ty) {
            let Some(Layout::Function(Callee::Constructor(class))) = self.types.layout(alternative)
            else {
                return Homes::ALL;
            };
            homes.insert(self.constructor_homes(class));
        }
        homes
    }

    /// The homes that the constructor of `class` reaches through its heritage: those of the
    /// built-in constructor that the root of the heritage extends, or every home where an
    /// expression chooses the parent.
    pub(super) fn constructor_homes(&self, class: ClassId) -> Homes {
        let root = self
            .index
            .ancestry(class)
            .fold(class, |_, ancestor| ancestor);
        let declaration = self.index.class(root).declaration;
        match (&declaration.extends_name, &declaration.extends_expr) {
            (Some(name), _) => Homes::constructor(name),
            (None, Some(_)) => Homes::ALL,
            (None, None) => Homes::constructor(""),
        }
    }

    /// Records that `reader` observes `observed` of the members at `homes` whose keys `query`
    /// selects, under keys it names when `named`.
    fn record_builtin_reads(
        &mut self,
        reader: InstanceId,
        observed: MemberRead,
        named: bool,
        homes: Homes,
        query: KeyQuery<'_>,
    ) {
        if homes.intersects(Homes::of(&[Home::FunctionPrototype])) {
            self.facts.flags.reads_function_name |= query.matches_name("name");
            self.facts.flags.reads_function_length |= query.matches_name("length");
        }
        if query.matches_name("constructor") {
            self.facts.reads_constructor = true;
        }
        // A computed key alone must not allocate the prototype registry. A wildcard
        // call that reaches a built-in installs its home with the method.
        if observed == MemberRead::Exact
            && !self.runs_natively(reader)
            && (query.matches_name("prototype") || query.matches_name("__proto__"))
        {
            self.facts.flags.reads_prototype = true;
        }
        if named && !self.runs_natively(reader) && query.matches_symbol("toStringTag") {
            self.facts.flags.reads_to_string_tag = true;
        }
        let observe_at_homes =
            |solver: &mut Self, entries: &[crate::engine::boundary::BuiltinEntry]| {
                for &entry in entries {
                    if homes.intersects(Homes::of(&[entry.home])) {
                        solver.observe_template(entry.template, reader, observed);
                    }
                }
            };
        match query {
            KeyQuery::Name(name) => {
                if let Some(entries) = self.index.builtins_by_name.get(name) {
                    observe_at_homes(self, entries);
                }
                if name == "toString"
                    && let Some(entries) = self.index.builtins_by_symbol.get("toStringTag")
                {
                    observe_at_homes(self, entries);
                }
                if let Some(methods) = self.index.class_methods_by_name.get(name) {
                    for &template in methods {
                        self.observe_template(template, reader, observed);
                    }
                }
            }
            KeyQuery::Symbol(symbol) => {
                if let Some(entries) = self.index.builtins_by_symbol.get(symbol) {
                    observe_at_homes(self, entries);
                }
            }
            KeyQuery::AllSymbols => {
                for &(_, entry) in &self.index.symbol_builtins {
                    if homes.intersects(Homes::of(&[entry.home])) {
                        self.observe_template(entry.template, reader, observed);
                    }
                }
            }
            KeyQuery::Getter(name) => {
                if let Some(entries) = self.index.builtins_by_name.get(name) {
                    for &entry in entries {
                        if homes.intersects(Homes::of(&[entry.home]))
                            && (matches!(entry.key, BuiltinKey::Getter(_))
                                || name == "__proto__" && matches!(entry.key, BuiltinKey::Name(_)))
                        {
                            self.observe_template(entry.template, reader, observed);
                        }
                    }
                }
                if name == "__proto__"
                    && let Some(methods) = self.index.class_methods_by_name.get("__proto__")
                {
                    for &template in methods {
                        self.observe_template(template, reader, observed);
                    }
                }
            }
            KeyQuery::AllGetters => {
                for &entry in &self.index.getter_builtins {
                    if homes.intersects(Homes::of(&[entry.home])) {
                        self.observe_template(entry.template, reader, observed);
                    }
                }
                if let Some(entries) = self.index.builtins_by_name.get("__proto__") {
                    for &entry in entries {
                        if homes.intersects(Homes::of(&[entry.home]))
                            && matches!(entry.key, BuiltinKey::Name(_))
                        {
                            self.observe_template(entry.template, reader, observed);
                        }
                    }
                }
                if let Some(methods) = self.index.class_methods_by_name.get("__proto__") {
                    for &template in methods {
                        self.observe_template(template, reader, observed);
                    }
                }
            }
            KeyQuery::AllNames => {
                if homes == Homes::ALL {
                    for &template in &self.index.named_builtin_templates {
                        self.observe_template(template, reader, observed);
                    }
                } else {
                    for home in homes.iter() {
                        for &entry in &self.index.builtins_by_home[home as usize] {
                            if !entry.key.is_symbol() || entry.key.symbol_named("toStringTag") {
                                self.observe_template(entry.template, reader, observed);
                            }
                        }
                    }
                }
                for &template in &self.index.all_public_class_methods {
                    self.observe_template(template, reader, observed);
                }
            }
            KeyQuery::Any => {
                if homes == Homes::ALL {
                    for (template, _) in self.index.builtins() {
                        self.observe_template(template, reader, observed);
                    }
                } else {
                    for home in homes.iter() {
                        for &entry in &self.index.builtins_by_home[home as usize] {
                            self.observe_template(entry.template, reader, observed);
                        }
                    }
                }
                for &template in &self.index.all_public_class_methods {
                    self.observe_template(template, reader, observed);
                }
            }
        }
    }

    /// Unknown keys in `runtime.ts` come from enumerable own names or replacer lists.
    /// Built-ins are non-enumerable unless a definition already observed the key.
    pub(super) fn record_key(
        &mut self,
        reader: InstanceId,
        receiver: Ty,
        (member, key): (hir_compat::MemberKey, Ty),
        observed: MemberRead,
    ) {
        let homes = self.member_homes(receiver);
        if let hir_compat::MemberKey::Computed(Expr::WellKnownSymbol(symbol), _) = member {
            return self.record_builtin_reads(
                reader,
                observed,
                true,
                homes,
                KeyQuery::Symbol(symbol),
            );
        }
        // A literal key's value is a widened string (see [Self::literal_type]).
        if let hir_compat::MemberKey::Named(name, _) = member {
            return self.record_builtin_reads(reader, observed, true, homes, KeyQuery::Name(name));
        }
        self.record_typed_key(reader, homes, key, observed);
    }

    pub(super) fn record_typed_key(
        &mut self,
        reader: InstanceId,
        homes: Homes,
        key: Ty,
        observed: MemberRead,
    ) {
        if self.is_index(key) {
            for &template in &self.index.numeric_class_methods {
                self.observe_template(template, reader, observed);
            }
            return;
        }
        if let TyKind::Literal(name) = self.types.kind(key) {
            self.record_builtin_reads(
                reader,
                observed,
                true,
                homes,
                KeyQuery::Name(name.get(self.ctx)),
            );
        } else if let Some(names) = self
            .types
            .literal_names(self.ctx, self.types.alternatives(key))
        {
            for name in names {
                self.record_builtin_reads(reader, observed, true, homes, KeyQuery::Name(name));
            }
        } else if key == Ty::SYMBOL {
            self.record_builtin_reads(reader, observed, true, homes, KeyQuery::AllSymbols);
        } else if !self.runs_natively(reader) {
            self.read_any_key(reader, observed, homes);
        }
    }

    /// Records that `reader` serializes the properties that a replacer list of names of type
    /// `names` selects. The serializer reads no key of a function, and skips a function value as
    /// it skips an absent key, so the list observes built-in getters and `__proto__` only.
    pub(super) fn read_listed_keys(&mut self, reader: InstanceId, names: Ty) {
        match self
            .types
            .literal_names(self.ctx, self.types.alternatives(names))
        {
            Some(listed) => {
                for name in listed {
                    self.record_builtin_reads(
                        reader,
                        MemberRead::Exact,
                        false,
                        Homes::ALL,
                        KeyQuery::Getter(name),
                    );
                }
            }
            None => {
                self.record_builtin_reads(
                    reader,
                    MemberRead::Wildcard,
                    false,
                    Homes::ALL,
                    KeyQuery::AllGetters,
                );
            }
        }
    }

    /// Records that `reader` observes, as `observed` caps, every built-in member under a key it
    /// does not name.
    fn read_any_key(&mut self, reader: InstanceId, observed: MemberRead, homes: Homes) {
        let read = if homes == Homes::ALL {
            observed.min(MemberRead::Wildcard)
        } else {
            observed
        };
        self.record_builtin_reads(reader, read, false, homes, KeyQuery::Any);
    }

    /// Whether a value of type `ty` may be an error: a dynamic value, a native error or an
    /// instance of a class, which may extend `Error`.
    fn may_be_error(&self, ty: Ty) -> bool {
        self.types.alternatives(ty).iter().any(|&alternative| {
            alternative == Ty::DYNAMIC
                || self.native_error(alternative)
                || self.types.class_of(alternative).is_some()
        })
    }

    /// Whether `ty` is a native error type such as `Error` or `TypeError`.
    pub(super) fn native_error(&self, ty: Ty) -> bool {
        self.direct_homes(self.types.kind(ty))
            .intersects(Homes::of(&[Home::ErrorPrototype]))
    }

    pub(super) fn note_protocol_write(
        &mut self,
        reader: InstanceId,
        index: Option<&Expr>,
        key: Ty,
    ) {
        if self.runs_natively(reader) {
            return;
        }
        if let Some(expr @ (Expr::WellKnownSymbol(_) | Expr::SymbolFor(_))) = index {
            self.facts
                .modified(Change::Protocol, Property::symbol(self.types, expr));
            return;
        }
        for ty in self.types.alternatives(key).to_vec() {
            let name = if let Some(field) = self.scalar_key(ty) {
                field
            } else if matches!(ty, Ty::DYNAMIC | Ty::OPEN) {
                Property::Any
            } else if matches!(self.key(ty), Key::Unknown) {
                Property::Index
            } else {
                continue;
            };
            self.facts.modified(Change::Protocol, name);
        }
    }

    pub(super) fn protocol_write(&mut self, reader: InstanceId, name: &str) -> bool {
        let key = origins::Property::Field(self.types.intern_name(name));
        self.facts
            .modified_at(self.types, reader, Change::Protocol, key)
    }

    /// Records that `reader` mutates a dynamic object, unless it is a `runtime.ts` function.
    pub(super) fn note_dynamic_mutation(&mut self, reader: InstanceId) {
        if !self.runs_natively(reader) {
            self.facts.flags.mutates_dynamic = true;
        }
    }

    /// A write to a dynamic object can reach every object that dynamic code reaches.
    pub(super) fn reshape_dynamic(&mut self, write: property::Selector) {
        let needs = self.dynamic_needs.join(write.dynamic_needs(self.types));
        if needs == self.dynamic_needs {
            return;
        }
        self.dynamic_needs = needs;
        let reached = (self.types.ids()).filter(|ty| self.dynamic_types.contains(ty.index()));
        for ty in reached.collect::<Vec<_>>() {
            self.settle_dynamic(ty);
        }
    }

    pub(super) fn settle_dynamic(&mut self, reached: Ty) {
        if !self.private_rows.contains(reached.index()) {
            self.reshape(reached, self.dynamic_needs);
        }
    }

    /// An object key can convert to an index on either access of an update.
    pub(super) fn may_index(&self, key: Ty) -> bool {
        self.types.alternatives(key).iter().any(|&item| {
            matches!(
                self.key(item),
                Key::Number | Key::IndexName | Key::BigInt | Key::Unknown
            )
        })
    }

    pub(super) fn is_index(&self, key: Ty) -> bool {
        matches!(self.key(key), Key::Number | Key::IndexName)
    }

    /// Records that a value reaches `home` and that the runtime reads each of its built-in
    /// functions: the iteration protocol calls a generator's methods without naming them.
    pub(super) fn read_home(&mut self, reader: InstanceId, home: Home) {
        self.record_home_read(reader, MemberRead::Exact, home);
    }

    fn record_home_read(&mut self, reader: InstanceId, observed: MemberRead, home: Home) {
        self.facts.reach(Homes::of(home.chain()));
        for &target in home.chain() {
            for &entry in &self.index.builtins_by_home[target as usize] {
                if entry.primary {
                    self.observe_template(entry.template, reader, observed);
                }
            }
        }
    }

    /// The built-in functions `op` observes. `operands` are its evaluated operands, or `None`
    /// when a boxed built-in function calls it with any. A descriptor of a key carries the value
    /// of the property it names and a definition of a key keeps the attributes and the value it
    /// omits, so each reads its key as a computed read does, and a key test or a deletion shows
    /// whether a member is installed ([MemberRead::Presence]); a definition of several reads the
    /// names its properties object holds. Own key lists show
    /// the installed names, symbols, or both. An installed descriptor or prototype stores any
    /// value where conversions look.
    pub(super) fn observe_reflectively(
        &mut self,
        reader: InstanceId,
        op: perry_mir::Intrinsic,
        operands: Option<&[(&Expr, Ty)]>,
    ) -> Result<()> {
        use perry_mir::Intrinsic::{
            JsonCreate, JsonCreateWith, JsonDefineProperties, JsonDefineProperty, JsonDescriptor,
            JsonDescriptors, JsonGetPrototype, JsonHasProperty, JsonIsExtensible, JsonIsFrozen,
            JsonIsSealed, JsonNames, JsonOwnKeys, JsonReflectDefineProperty, JsonReflectDelete,
            JsonReflectSetPrototype, JsonSetPrototype, JsonSymbols,
        };
        // The Reflect forms observe what the operations whose failure they return observe.
        let op = match op {
            JsonReflectDefineProperty => JsonDefineProperty,
            JsonReflectSetPrototype => JsonSetPrototype,
            op => op,
        };
        let second = operands.map(|operands| operands.get(1).copied());
        let lists = !self.runs_natively(reader);
        match op {
            JsonDescriptor | JsonHasProperty | JsonDefineProperty | JsonReflectDelete => {
                let observed = match op {
                    JsonReflectDelete => MemberRead::Integrity,
                    JsonHasProperty => MemberRead::Presence,
                    _ => MemberRead::Exact,
                };
                match operands {
                    Some([(_, receiver), (index, key), ..]) => self.record_key(
                        reader,
                        *receiver,
                        (hir_compat::MemberKey::computed(index, 0), *key),
                        observed,
                    ),
                    _ => self.read_any_key(reader, observed, Homes::ALL),
                }
            }
            JsonDefineProperties | JsonCreateWith => match second {
                Some(None) => {}
                Some(Some((_, properties))) => self.read_fields(reader, properties),
                None => self.record_builtin_reads(
                    reader,
                    MemberRead::Wildcard,
                    false,
                    Homes::ALL,
                    KeyQuery::Any,
                ),
            },
            JsonNames if lists => {
                self.record_builtin_reads(
                    reader,
                    MemberRead::Exact,
                    true,
                    Homes::ALL,
                    KeyQuery::AllNames,
                );
            }
            JsonSymbols if lists => {
                self.record_builtin_reads(
                    reader,
                    MemberRead::Exact,
                    true,
                    Homes::ALL,
                    KeyQuery::AllSymbols,
                );
            }
            JsonOwnKeys | JsonDescriptors if lists => {
                self.record_builtin_reads(
                    reader,
                    MemberRead::Exact,
                    true,
                    Homes::ALL,
                    KeyQuery::Any,
                );
            }
            _ => {}
        }
        let target = operands
            .and_then(|ops| ops.first())
            .map(|&(_, target)| target);
        // A descriptor or an integrity test of a dynamic value shows the attributes of its
        // properties.
        let dynamic_target =
            target.is_none_or(|target| self.types.alternatives(target).contains(&Ty::DYNAMIC));
        match op {
            JsonDescriptor | JsonDescriptors if dynamic_target => {
                self.facts.flags.shows_descriptors = true;
            }
            JsonIsExtensible | JsonIsSealed | JsonIsFrozen if dynamic_target => {
                self.facts.flags.tests_integrity = true;
            }
            _ => {}
        }
        // A descriptor of an error's `stack`, or a definition that keeps half of it, holds the
        // getter and setter that `runtime.ts` makes.
        if matches!(
            op,
            JsonDescriptor | JsonDescriptors | JsonDefineProperty | JsonDefineProperties
        ) && lists
            && target.is_none_or(|target| self.may_be_error(target))
        {
            self.require_shared(Runtime::StackAccessors)?;
        }
        if op == JsonGetPrototype {
            self.facts.flags.reads_prototype = true;
        }
        match op {
            JsonSetPrototype | JsonDefineProperties => {
                self.note_protocol_write(reader, None, Ty::DYNAMIC)
            }
            JsonDefineProperty | JsonReflectDelete => {
                let (index, key) = second.flatten().unzip();
                self.note_protocol_write(reader, index, key.unwrap_or(Ty::DYNAMIC));
            }
            _ => {}
        }
        // A deletion can leave a hole in an array, and a definition holes before an element or
        // a longer length.
        if matches!(
            op,
            JsonReflectDelete | JsonDefineProperty | JsonDefineProperties
        ) {
            self.note_element_write(target.unwrap_or(Ty::DYNAMIC));
        }
        if matches!(
            op,
            JsonDefineProperty
                | JsonDefineProperties
                | JsonCreate
                | JsonCreateWith
                | JsonSetPrototype
                | JsonReflectDelete
        ) {
            if !matches!(op, JsonCreate | JsonCreateWith) {
                self.note_dynamic_mutation(reader);
            }
            self.place(Ty::DYNAMIC)?;
        }
        if let Some(function) = Runtime::for_intrinsic(op) {
            self.reflective_call(reader, function, operands)?;
        }
        Ok(())
    }

    /// Records that `reader` reads the built-in functions the field names of `object` name, or
    /// any when its fields are not known.
    fn read_fields(&mut self, reader: InstanceId, object: Ty) {
        let stripped = self.types.strip_nullish(object).0;
        match self.object_props_of(stripped) {
            Some(props) => {
                for prop in props {
                    let name = self.types.name_str(prop.name).to_owned();
                    self.read_builtins_at(reader, Homes::ALL, &name);
                }
            }
            None if self.runs_natively(reader) => {}
            None => {
                self.record_builtin_reads(
                    reader,
                    MemberRead::Exact,
                    true,
                    Homes::ALL,
                    KeyQuery::Any,
                );
            }
        }
    }

    /// Template order is property order. Constructors precede their static members.
    pub(super) fn installed_builtins(&self, live: &BitSet) -> Vec<super::super::InstalledBuiltin> {
        let flags = &self.facts.flags;
        self.index
            .builtins()
            .filter_map(|(template, builtin)| {
                let usage = self.template_uses[template];
                let arm = usage
                    .arm
                    .filter(|&id| live.contains(self.boxed[id].target.index()));
                if arm.is_none() {
                    let (_, read) = usage.reader?;
                    let observable = match read {
                        MemberRead::Integrity => {
                            flags.reads_prototype
                                || flags.uses_global_this
                                || builtin.home.is_static()
                                || builtin.key.is_getter()
                        }
                        MemberRead::Presence => true,
                        _ => builtin.data().is_some(),
                    };
                    if !observable || builtin.keys_at(flags.homes).next().is_none() {
                        return None;
                    }
                }
                Some(super::super::InstalledBuiltin { builtin, arm })
            })
            .collect()
    }

    /// The row that boxes the class method `template` for the first reader of its value.
    fn method_row(&self, template: TemplateId) -> Option<(TemplateId, InstanceId, MemberRead)> {
        let (reader, observed) = self.template_uses[template].reader?;
        (observed > MemberRead::Presence).then_some((template, reader, MemberRead::Exact))
    }

    fn current_activation_state(&self) -> ActivationState {
        ActivationState {
            homes: self.facts.flags.homes,
            boxed_call: self.facts.flags.observes(DynamicSource::BoxedCall),
            reads_constructor: self.facts.reads_constructor,
            mutates_dynamic: self.facts.flags.mutates_dynamic,
            dynamic_epoch: self.facts.dynamic_epoch,
            observed_epoch: self.observed_epoch,
        }
    }

    /// Boxes each built-in function whose name a dynamic value reads and whose home dynamic
    /// values reach, and each such static method of a class whose constructor is a dynamic
    /// value. These facts only grow, so the order in which they arrive does not matter.
    pub(super) fn activate_builtins(&mut self) -> Result<()> {
        self.plan_property_calls()?;
        loop {
            let current = self.current_activation_state();
            if current == self.activation_state {
                break;
            }
            let prev = self.activation_state;
            self.activation_state = current;
            if self.facts.reads_constructor
                && self.facts.flags.mutates_dynamic
                && (!prev.reads_constructor
                    || !prev.mutates_dynamic
                    || current.dynamic_epoch != prev.dynamic_epoch)
            {
                for (&cid, class) in &self.index.classes {
                    if !self.facts.escaped_constructors.contains(cid.0 as usize)
                        && class
                            .identity_template()
                            .is_some_and(|template| self.facts.dynamic.contains(template.index()))
                    {
                        self.facts.escape_constructor(self.index, cid);
                    }
                }
                self.activation_state.dynamic_epoch = self.facts.dynamic_epoch;
            }
            let homes = self.facts.flags.homes;
            let boxed_call = self.facts.flags.observes(DynamicSource::BoxedCall);
            let mut rows = Vec::new();
            let mut string_iter = None;
            let mut i = 0;
            while i < self.pending_builtins.len() {
                let template = self.pending_builtins[i];
                let TemplateKind::Builtin(row) = self.index.view(template).kind else {
                    self.pending_builtins.swap_remove(i);
                    continue;
                };
                let is_string_iter =
                    row.action == crate::engine::boundary::BoxedBuiltin::StringIterator;
                let usage = self.template_uses[template];
                if usage.arm.is_some()
                    && (!is_string_iter || self.string_iterator_home == Some(MemberRead::Exact))
                {
                    self.pending_builtins.swap_remove(i);
                    continue;
                }
                if row.keys_at(homes).next().is_some()
                    && let Some((reader, observed)) = usage.reader
                    && (observed == MemberRead::Exact
                        || (observed == MemberRead::Wildcard && boxed_call))
                {
                    if is_string_iter && self.string_iterator_home < Some(observed) {
                        string_iter = Some((reader, observed));
                    }
                    if usage.arm.is_none() {
                        rows.push((template, reader));
                    }
                    if !is_string_iter || observed == MemberRead::Exact {
                        self.pending_builtins.swap_remove(i);
                        continue;
                    }
                }
                i += 1;
            }
            let mut j = 0;
            while j < self.pending_class_methods.len() {
                let (template, cid, home) = self.pending_class_methods[j];
                if self.template_uses[template].arm.is_some() {
                    self.pending_class_methods.swap_remove(j);
                    continue;
                }
                let class = self.index.class(cid);
                let dynamic = class
                    .identity_template()
                    .is_some_and(|id| self.facts.dynamic.contains(id.index()));
                let reachable = match home {
                    ClassHome::Constructor => {
                        self.facts.escaped_constructors.contains(cid.0 as usize)
                            || self.facts.reads_constructor && dynamic
                    }
                    ClassHome::Prototype => dynamic,
                };
                if reachable && let Some((template, reader, _)) = self.method_row(template) {
                    rows.push((template, reader));
                    self.pending_class_methods.swap_remove(j);
                    continue;
                }
                j += 1;
            }
            if let Some((reader, observed)) = string_iter {
                self.string_iterator_home = Some(observed);
                self.record_home_read(reader, observed, Home::StringIteratorPrototype);
            }
            for (template, reader) in rows {
                self.boxed_arm(template.uncaptured(), reader)?;
            }
        }
        Ok(())
    }
}
