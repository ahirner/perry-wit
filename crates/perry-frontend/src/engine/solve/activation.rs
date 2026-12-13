//! Built-in function reading, reflective observation, and activation.
use super::*;

enum Key {
    Number,
    IndexName,
    Name(shapes::TypeName),
    BigInt,
    Other,
    Unknown,
}

impl<'h, 'a> Solver<'h, 'a> {
    fn key(&self, ty: Ty) -> Key {
        match self.types.kind(ty) {
            TyKind::Literal(name)
                if perry_mir::array_index(name.get(self.ctx).as_bytes()).is_none() =>
            {
                Key::Name(name)
            }
            TyKind::NumberLiteral(bits)
                if perry_mir::numeric_index(f64::from_bits(bits)).is_none() =>
            {
                Key::Other
            }
            TyKind::Literal(_) => Key::IndexName,
            TyKind::Number | TyKind::NumberLiteral(_) | TyKind::Int32 => Key::Number,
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
    pub(super) fn may_name(&self, key: Ty, names: &[&str]) -> bool {
        self.types
            .alternatives(&key)
            .iter()
            .any(|&ty| match self.key(ty) {
                Key::Name(name) => names.contains(&name.get(self.ctx).as_str()),
                Key::Unknown => true,
                _ => false,
            })
    }

    pub(super) fn eval_presence(
        &mut self,
        s: &mut EvalState<'h>,
        site: &'h Expr,
        object: &'h Expr,
        key: &'h Expr,
    ) -> Result<Ty> {
        let inherited = matches!(site, Expr::In { .. });
        let member = hir_compat::MemberKey::computed(key, 0);
        let (receiver, name) = if inherited {
            let name = self.eval_expr(s, key)?;
            (self.eval_object(s, object, member)?, name)
        } else {
            (
                self.eval_object(s, object, member)?,
                self.eval_expr(s, key)?,
            )
        };
        let name = self.literal_type(key).unwrap_or(name);
        if self.types.kind(receiver).is_array() && matches!(self.key(name), Key::Number) {
            self.record_site(s.inst, site, SiteResolution::NativeSlot);
            return Ok(Ty::BOOLEAN);
        }
        self.clear_site(s.inst, site);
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
                && let Some(field) = builtins::property_type(
                    self.ctx,
                    self.decls,
                    self.types,
                    record,
                    &n.to_string(),
                )
            {
                return Some(field);
            }
            self.make_dynamic(record);
            return Some(Ty::DYNAMIC);
        }
        let kind = self.types.kind(receiver);
        (self.native_properties(receiver)
            && key != Ty::BOTTOM
            && (!kind.is_array() && builtins::typed_array(self.ctx, self.decls, kind).is_none()
                || position.is_none() && !matches!(self.key(key), Key::Number)))
        .then_some(Ty::DYNAMIC)
    }

    pub(super) fn note_function_write(&mut self, receiver: Ty, key: Ty) {
        self.facts.flags.reads_function_name |= self.may_name(key, &["name"]);
        self.facts.flags.reads_function_length |= self.may_name(key, &["length"]);
        if self.may_name(key, &["call", "apply"]) {
            self.facts
                .observe_dynamic_source(DynamicSource::CallOrApplyWrite);
            self.make_dynamic(receiver);
        }
    }

    /// Effects of copying all enumerable own keys from a source to the target of Object.assign.
    pub(super) fn note_assigned_keys(&mut self, target: Ty, expr: &'h Expr, source: Ty) {
        if let Some(mut fields) =
            hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        {
            if fields.any(|(name, _)| name == "then") {
                self.facts.observe_dynamic_source(DynamicSource::ThenWrite);
            }
        } else if self.may_be_object(source) {
            self.facts.observe_dynamic_source(DynamicSource::ThenWrite);
            self.note_iterator_write(target);
        }
    }

    /// Records that a property read or write touches function `name` or `length` metadata.
    pub(super) fn note_function_meta_name(&mut self, property: &str) {
        if property == "name" {
            self.facts.flags.reads_function_name = true;
        } else if property == "length" {
            self.facts.flags.reads_function_length = true;
        }
    }

    /// Records that `reader` reads the built-in functions and static methods whose keys `read`
    /// selects. [Self::activate_builtins] boxes those whose holder dynamic values reach.
    pub(super) fn read_builtins(&mut self, reader: InstanceId, read: impl Fn(BuiltinKey) -> bool) {
        self.record_builtin_reads(reader, MemberRead::Exact, true, Homes::ALL, read);
    }

    /// Records that `reader` reads the member `name` of a value whose prototype chain reaches
    /// `homes`: the built-in functions under that key there, and the static methods of that name.
    pub(super) fn read_builtins_at(&mut self, reader: InstanceId, homes: Homes, name: &str) {
        self.record_builtin_reads(reader, MemberRead::Exact, true, homes, |key| {
            key.named(name)
        });
    }

    pub(super) fn member_homes(&mut self, ty: Ty) -> Homes {
        if self.record_shape(ty).is_some() {
            return Homes::of(&[Home::ObjectPrototype]);
        }
        let mut homes = Homes::default();
        for &alternative in self.types.alternatives(&ty) {
            let TyKind::ClassConstructor(class) = self.types.kind(alternative) else {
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

    /// Records that `reader` observes `observed` of the members at `homes` whose keys `read`
    /// selects, under keys it names when `named`.
    fn record_builtin_reads(
        &mut self,
        reader: InstanceId,
        observed: MemberRead,
        named: bool,
        homes: Homes,
        read: impl Fn(BuiltinKey) -> bool,
    ) {
        if read(BuiltinKey::Name("constructor")) {
            self.facts.reads_constructor = true;
        }
        // A computed key alone must not allocate the prototype registry. A wildcard
        // call that reaches a built-in installs its home with the method.
        if observed == MemberRead::Exact
            && !self.reads_enumerable_keys(reader)
            && (read(BuiltinKey::Name("prototype")) || read(BuiltinKey::Name("__proto__")))
        {
            self.facts.flags.reads_prototype = true;
        }
        if named && !self.reads_enumerable_keys(reader) && read(BuiltinKey::Symbol("toStringTag")) {
            self.facts.flags.reads_to_string_tag = true;
        }
        let reads_to_string = read(BuiltinKey::Name("toString"));
        for template in self.index.builtins() {
            if let TemplateKind::Builtin(builtin) = self.index.view(template).kind
                && builtin.homes().intersects(homes)
                && (builtin.matches(&read)
                    || (reads_to_string && builtin.key.symbol_named("toStringTag")))
            {
                self.template_uses[template].observe(reader, observed);
            }
        }
        self.record_class_reads(reader, observed, |name| read(BuiltinKey::Name(name)));
    }

    fn record_class_reads(
        &mut self,
        reader: InstanceId,
        observed: MemberRead,
        matches: impl Fn(&str) -> bool,
    ) {
        for class in self.index.classes.values() {
            for &(member, template) in &class.members {
                if !member.private() && member.kind == MemberKind::Method && matches(member.name) {
                    self.template_uses[template].observe(reader, observed);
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
            return self.record_builtin_reads(reader, observed, true, homes, |key| {
                key.symbol_named(symbol)
            });
        }
        // A literal key's value is a widened string (see [Self::literal_type]).
        if let hir_compat::MemberKey::Named(name, _) = member {
            self.note_function_meta_name(name);
            return self.record_builtin_reads(reader, observed, true, homes, |key| key.named(name));
        }
        if self.is_index(key) {
            self.record_class_reads(reader, observed, |name| name.parse::<f64>().is_ok());
            return;
        }
        if let Some(names) = self.literal_names(key) {
            let ctx = self.ctx;
            for &name in &names {
                self.note_function_meta_name(name.get(ctx).as_str());
            }
            self.record_builtin_reads(reader, observed, true, homes, |key| {
                names.iter().any(|&name| key.named(name.get(ctx).as_str()))
            });
        } else if key == Ty::SYMBOL {
            self.record_builtin_reads(reader, observed, true, homes, |key| key.is_symbol());
        } else if !self.reads_enumerable_keys(reader) {
            self.read_any_key(reader, observed, homes);
        }
    }

    /// The names a key of type `key` can be, if each alternative is a string literal.
    fn literal_names(&self, key: Ty) -> Option<Vec<shapes::TypeName>> {
        (self.types.alternatives(&key).iter())
            .map(|&alternative| match self.types.kind(alternative) {
                TyKind::Literal(name) => Some(name),
                _ => None,
            })
            .collect()
    }

    /// Records that `reader` serializes the properties that a replacer list of names of type
    /// `names` selects. The serializer reads no key of a function, and skips a function value as
    /// it skips an absent key, so the list observes built-in getters and `__proto__` only.
    pub(super) fn read_listed_keys(&mut self, reader: InstanceId, names: Ty) {
        let ctx = self.ctx;
        let listed = self.literal_names(names);
        let selected = |name: &str| {
            (listed.as_ref()).is_none_or(|names| names.iter().any(|listed| listed.get(ctx) == name))
        };
        let observed = if listed.is_some() {
            MemberRead::Exact
        } else {
            MemberRead::Wildcard
        };
        self.record_builtin_reads(reader, observed, false, Homes::ALL, |key| match key {
            BuiltinKey::Getter(name) => selected(name),
            BuiltinKey::Name(name) => name == "__proto__" && selected(name),
            BuiltinKey::Field(_) | BuiltinKey::Symbol(_) | BuiltinKey::SymbolGetter(_) => false,
        });
    }

    /// Records that `reader` observes, as `observed` caps, every built-in member under a key it
    /// does not name.
    fn read_any_key(&mut self, reader: InstanceId, observed: MemberRead, homes: Homes) {
        self.facts.flags.reads_function_name = true;
        self.facts.flags.reads_function_length = true;
        let read = if homes == Homes::ALL {
            observed.min(MemberRead::Wildcard)
        } else {
            observed
        };
        self.record_builtin_reads(reader, read, false, homes, |_| true);
    }

    /// Whether a value of type `ty` may be an error: a dynamic value, a native error or an
    /// instance of a class, which may extend `Error`.
    fn may_be_error(&self, ty: Ty) -> bool {
        self.types.alternatives(&ty).iter().any(|&alternative| {
            alternative == Ty::DYNAMIC
                || self.native_error(alternative)
                || matches!(self.types.kind(alternative), TyKind::ClassInst(_))
        })
    }

    /// Whether `ty` is a native error type such as `Error` or `TypeError`.
    pub(super) fn native_error(&self, ty: Ty) -> bool {
        self.direct_homes(self.types.kind(ty))
            .intersects(Homes::of(&[Home::ErrorPrototype]))
    }

    /// Whether `reader` is a function of the runtime module, which reads computed keys and key
    /// lists only for enumerable own properties and replacer lists (see [Self::record_key]): a
    /// built-in member observes what its row does.
    pub(super) fn reads_enumerable_keys(&self, reader: InstanceId) -> bool {
        self.index.in_runtime(self.instances[reader].template)
    }

    /// Guest operations summarize writes before their runtime implementations erase operands.
    /// A receiver with known storage still carries that write back to its caller.
    fn observes_property_write(&self, reader: InstanceId, target: Ty) -> bool {
        !self.runs_natively(reader)
            || self
                .types
                .alternatives(&target)
                .iter()
                .any(|&ty| self.types.view_properties(ty).is_some())
    }

    /// Records that `reader` writes, defines or deletes a key of type `key`, written as `index`
    /// when known. Changing a user object's own `Symbol.iterator` replaces or exposes the
    /// iterator that only the iterator protocol of `runtime.ts` follows.
    pub(super) fn note_symbol_key(
        &mut self,
        reader: InstanceId,
        target: Ty,
        index: Option<&Expr>,
        key: Ty,
    ) {
        if !self.observes_property_write(reader, target) {
            return;
        }
        let iterator_key = match index {
            Some(Expr::WellKnownSymbol(name)) => *name == "iterator",
            _ => self.types.alternatives(&key).iter().any(|&a| {
                matches!(
                    self.types.kind(a),
                    TyKind::Symbol | TyKind::Dynamic | TyKind::Open
                )
            }),
        };
        if iterator_key {
            self.note_iterator_write(target);
        }
    }

    fn note_iterator_write(&mut self, target: Ty) {
        self.facts
            .observe_dynamic_source(DynamicSource::IteratorProtocol);
        for &ty in self.types.alternatives(&target) {
            let kind = if matches!(ty, Ty::OPEN | Ty::DYNAMIC) {
                Some(perry_mir::ValueKind::Json)
            } else {
                builtins::typed_array(self.ctx, self.decls, self.types.kind(ty))
            };
            if let Some(kind) = kind {
                self.facts
                    .observe_dynamic_source(DynamicSource::IteratorWrite(kind));
                if let Some(properties) = self.types.view_properties(ty) {
                    self.facts.set(properties, Ty::SYMBOL);
                } else {
                    self.facts
                        .observe_dynamic_source(DynamicSource::UnknownIteratorWrite(kind));
                }
            }
        }
    }

    /// Records that `reader` mutates a dynamic object, unless it is a `runtime.ts` function.
    pub(super) fn note_dynamic_mutation(&mut self, reader: InstanceId) {
        if !self.reads_enumerable_keys(reader) {
            self.facts.flags.mutates_dynamic = true;
        }
    }

    /// An object key can convert to an index on either access of an update.
    pub(super) fn may_index(&self, key: Ty) -> bool {
        self.types.alternatives(&key).iter().any(|&item| {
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

    pub(super) fn record_home_read(
        &mut self,
        reader: InstanceId,
        observed: MemberRead,
        home: Home,
    ) {
        self.facts.flags.homes.insert(Homes::of(&[home]));
        for template in self.index.builtins() {
            if let TemplateKind::Builtin(builtin) = self.index.view(template).kind
                && builtin.home == home
            {
                self.template_uses[template].observe(reader, observed);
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
        let lists = !self.reads_enumerable_keys(reader);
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
                    |_| true,
                ),
            },
            JsonNames if lists => {
                self.facts.flags.reads_function_name = true;
                self.facts.flags.reads_function_length = true;
                self.read_builtins(reader, |key| !key.is_symbol());
            }
            JsonSymbols if lists => {
                self.read_builtins(reader, |key| key.is_symbol());
            }
            JsonOwnKeys | JsonDescriptors if lists => {
                self.facts.flags.reads_function_name = true;
                self.facts.flags.reads_function_length = true;
                self.read_builtins(reader, |_| true);
            }
            _ => {}
        }
        let target = operands
            .and_then(|ops| ops.first())
            .map(|&(_, target)| target);
        // A descriptor or an integrity test of a dynamic value shows the attributes of its
        // properties.
        let dynamic_target =
            target.is_none_or(|target| self.types.alternatives(&target).contains(&Ty::DYNAMIC));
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
        let receiver = target.unwrap_or(Ty::DYNAMIC);
        if op == JsonSetPrototype && self.observes_property_write(reader, receiver) {
            self.facts.observe_dynamic_source(DynamicSource::ThenWrite);
            self.note_iterator_write(receiver);
        }
        if matches!(
            op,
            JsonDefineProperty | JsonDefineProperties | JsonReflectDelete
        ) && self.observes_property_write(reader, receiver)
        {
            let (index, key) = second.flatten().unzip();
            let key = key.unwrap_or(Ty::DYNAMIC);
            if self.may_name(key, &["then"]) {
                self.facts.observe_dynamic_source(DynamicSource::ThenWrite);
            }
            self.note_symbol_key(reader, receiver, index, key);
            if (receiver == Ty::DYNAMIC || self.types.has_func(receiver))
                && self.may_name(key, &["call", "apply"])
            {
                self.facts
                    .observe_dynamic_source(DynamicSource::CallOrApplyWrite);
            }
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
        if op == JsonHasProperty
            && let Some(&[(target, _), (index, key)]) = operands
            && !self.runs_natively(reader)
            && self.may_be_object(key)
        {
            self.make_dynamic(key);
            if self.operand_may_call(reader, index, key, true) {
                let args = [target, index].map(|expr| Value::dynamic(self.operand(expr).origin));
                self.record_runtime_call(reader, Runtime::HasProperty, &args, None)?;
            }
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
                let names: Vec<String> = props
                    .iter()
                    .map(|prop| self.types.name_str(prop.name).to_string())
                    .collect();
                for name in &names {
                    self.note_function_meta_name(name);
                }
                self.read_builtins(reader, |key| names.iter().any(|name| key.named(name)));
            }
            None if self.reads_enumerable_keys(reader) => {}
            None => {
                self.facts.flags.reads_function_name = true;
                self.facts.flags.reads_function_length = true;
                self.read_builtins(reader, |_| true);
            }
        }
    }

    /// Template order is property order. Constructors precede their static members.
    pub(super) fn installed_builtins(&self, live: &BitSet) -> Vec<super::super::InstalledBuiltin> {
        let flags = &self.facts.flags;
        self.index
            .builtins()
            .filter_map(|template| {
                let TemplateKind::Builtin(builtin) = self.index.view(template).kind else {
                    return None;
                };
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
                                || builtin.home.constructor().is_some()
                        }
                        MemberRead::Presence => true,
                        _ => builtin.data().is_some(),
                    };
                    if !observable || !builtin.homes().intersects(flags.homes) {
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

    /// Boxes each built-in function whose name a dynamic value reads and whose home dynamic
    /// values reach, and each such static method of a class whose constructor is a dynamic
    /// value. These facts only grow, so the order in which they arrive does not matter.
    pub(super) fn activate_builtins(&mut self) -> Result<()> {
        if self.facts.flags.observes(DynamicSource::BoxedCall) {
            self.require_shared(Runtime::OrdinaryGet)?;
            self.require_shared(Runtime::AssignProperty)?;
        }
        if self.facts.flags.shows_descriptors && self.facts.flags.reads_prototype {
            // A descriptor of a built-in prototype's configurable data property shows the getter
            // and setter that `runtime.ts` makes before the built-ins are frozen.
            self.require_shared(Runtime::Overrides)?;
        }
        loop {
            if self.facts.reads_constructor && self.facts.flags.mutates_dynamic {
                for (&cid, class) in &self.index.classes {
                    if class
                        .identity_template()
                        .is_some_and(|template| self.facts.dynamic.contains(template.index()))
                    {
                        self.facts.escape_constructor(self.index, cid);
                    }
                }
            }
            let homes = self.facts.flags.homes;
            let mut rows: Vec<_> = self
                .index
                .builtins()
                .filter_map(|template| match self.index.view(template).kind {
                    TemplateKind::Builtin(builtin) if builtin.homes().intersects(homes) => {
                        let (reader, observed) = self.template_uses[template].reader?;
                        // A wildcard reaches a method body through a boxed call. Evaluating it
                        // earlier would let its own callback calls activate the whole dispatcher.
                        let callable = observed == MemberRead::Exact
                            || (observed == MemberRead::Wildcard
                                && self.facts.flags.observes(DynamicSource::BoxedCall));
                        (callable && builtin.data().is_none())
                            .then_some((template, reader, observed))
                    }
                    _ => None,
                })
                .collect();
            for (&cid, class) in &self.index.classes {
                let dynamic = class
                    .identity_template()
                    .is_some_and(|template| self.facts.dynamic.contains(template.index()));
                let constructor = self.facts.escaped_constructors.contains(cid.0 as usize)
                    || self.facts.reads_constructor && dynamic;
                for &(member, template) in &class.members {
                    let reachable = match member.home {
                        ClassHome::Constructor => constructor,
                        ClassHome::Prototype => dynamic,
                    };
                    if reachable && (member.private() || member.kind == MemberKind::Method) {
                        rows.extend(self.method_row(template));
                    }
                }
            }
            let before = self.facts.flags.homes;
            let mut extra = Vec::new();
            for &(template, reader, observed) in &rows {
                if let TemplateKind::Builtin(builtin) = self.index.view(template).kind {
                    use crate::engine::boundary::BoxedBuiltin::*;
                    let needed: &[Home] = match builtin.action {
                        StringIterator => &[Home::StringIteratorPrototype, Home::IteratorPrototype],
                        _ if builtin.home == Home::GeneratorPrototype => &[Home::IteratorPrototype],
                        _ => &[],
                    };
                    for &home in needed {
                        extra.push((reader, observed, home));
                    }
                }
            }
            for (reader, observed, home) in extra {
                self.record_home_read(reader, observed, home);
            }
            for (template, reader, _) in rows {
                self.boxed_arm(template.uncaptured(), reader)?;
            }
            if self.facts.flags.homes == before {
                break;
            }
        }
        Ok(())
    }
}
