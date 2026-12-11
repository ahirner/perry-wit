//! Built-in function reading, reflective observation, and activation.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn mark_mutates_call_or_apply(&mut self) {
        if !self.facts.mutates_call_or_apply {
            self.facts.mutates_call_or_apply = true;
            self.facts.mark(Fact::MutatesCallOrApply);
        }
    }

    /// Records a write of key `key` that may define an own `call` or `apply`, and returns whether
    /// it may.
    pub(super) fn note_call_or_apply_write_key(&mut self, key: Ty) -> bool {
        if self.is_index(key) || key == Ty::SYMBOL {
            return false;
        }
        let mut hits = false;
        let mut all_literals = true;
        for &alternative in self.types.alternatives(&key) {
            if let TyKind::Literal(name) = self.types.kind(alternative) {
                if matches!(name.get(self.ctx).as_str(), "call" | "apply") {
                    hits = true;
                }
            } else {
                all_literals = false;
            }
        }
        if hits || !all_literals {
            self.mark_mutates_call_or_apply();
        }
        hits || !all_literals
    }

    pub(super) fn mark_mutates_then(&mut self) {
        if !self.facts.mutates_then {
            self.facts.mutates_then = true;
            self.facts.mark(Fact::MutatesThen);
        }
    }

    pub(super) fn note_then_write_key(&mut self, key: Ty) {
        if self.is_index(key) || key == Ty::SYMBOL {
            return;
        }
        let mut hits = false;
        let mut all_literals = true;
        for &alternative in self.types.alternatives(&key) {
            if let TyKind::Literal(name) = self.types.kind(alternative) {
                if name.get(self.ctx).as_str() == "then" {
                    hits = true;
                }
            } else {
                all_literals = false;
            }
        }
        if hits || !all_literals {
            self.mark_mutates_then();
        }
    }

    /// Effects of copying all enumerable own keys from a source to the target of Object.assign.
    pub(super) fn note_assigned_keys(&mut self, target: Ty, expr: &'h Expr, source: Ty) {
        if let Some(mut fields) =
            hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr))
        {
            if fields.any(|(name, _)| name == "then") {
                self.mark_mutates_then();
            }
        } else if self.may_be_object(source) {
            self.mark_mutates_then();
            self.note_iterator_write(target);
        }
    }

    /// Records that a property read or write touches function `name` or `length` metadata.
    pub(super) fn note_function_meta_name(&mut self, property: &str) {
        if property == "name" {
            self.facts.reads_function_name = true;
        } else if property == "length" {
            self.facts.reads_function_length = true;
        }
    }

    /// Records that a computed key read or write may touch function `name` or `length` metadata.
    pub(super) fn note_function_meta_key(&mut self, key: Ty) {
        if self.is_index(key) || key == Ty::SYMBOL {
            return;
        }
        let mut all_literals = true;
        for &alternative in self.types.alternatives(&key) {
            if let TyKind::Literal(name) = self.types.kind(alternative) {
                match name.get(self.ctx).as_str() {
                    "name" => self.facts.reads_function_name = true,
                    "length" => self.facts.reads_function_length = true,
                    _ => {}
                }
            } else {
                all_literals = false;
            }
        }
        if !all_literals {
            self.facts.reads_function_name = true;
            self.facts.reads_function_length = true;
        }
    }

    /// Records that `reader` reads the built-in functions and static methods whose keys `read`
    /// selects. [Self::activate_builtins] boxes those whose holder dynamic values reach.
    pub(super) fn read_builtins(&mut self, reader: InstanceId, read: impl Fn(BuiltinKey) -> bool) {
        self.record_builtin_reads(reader, BuiltinRead::Exact, true, Homes::ALL, read);
    }

    /// Records that `reader` observes whether the built-in members at `homes` under the key
    /// `name` are installed ([BuiltinRead::Presence]).
    pub(super) fn observe_builtins(&mut self, reader: InstanceId, homes: Homes, name: &str) {
        let read = |key: BuiltinKey| key.named(name);
        self.record_builtin_reads(reader, BuiltinRead::Presence, true, homes, read);
    }

    /// Records that `reader` reads the member `name` of a value whose prototype chain reaches
    /// `homes`: the built-in functions under that key there, and the static methods of that name.
    pub(super) fn read_builtins_at(&mut self, reader: InstanceId, homes: Homes, name: &str) {
        self.record_builtin_reads(reader, BuiltinRead::Exact, true, homes, |key| {
            key.named(name)
        });
    }

    /// The homes where a member of a value of type `ty` can be found: for a class value those
    /// that its constructor reaches through its heritage, and every home for another value.
    pub(super) fn member_homes(&self, ty: Ty) -> Homes {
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
        observed: BuiltinRead,
        named: bool,
        homes: Homes,
        read: impl Fn(BuiltinKey) -> bool,
    ) {
        if read(BuiltinKey::Name("constructor")) {
            self.facts.reads_constructor = true;
        }
        // `runtime.ts` reads only enumerable properties, which a prototype never is, and a
        // member observed only as installed holds no prototype.
        if observed != BuiltinRead::Presence
            && !self.reads_enumerable_keys(reader)
            && (read(BuiltinKey::Name("prototype")) || read(BuiltinKey::Name("__proto__")))
        {
            self.facts.reads_prototype = true;
        }
        if named && !self.reads_enumerable_keys(reader) && read(BuiltinKey::Symbol("toStringTag")) {
            self.facts.reads_to_string_tag = true;
        }
        let reads_to_string = read(BuiltinKey::Name("toString"));
        for (template, first) in self.index.builtins().zip(&mut self.builtin_readers) {
            if let TemplateKind::Builtin(builtin) = self.index.view(template).kind
                && builtin.homes().intersects(homes)
                && (builtin.matches(&read)
                    || (reads_to_string && builtin.key.symbol_named("toStringTag")))
            {
                observe(first, reader, observed);
            }
        }
        self.record_class_reads(reader, observed, |name| read(BuiltinKey::Name(name)));
    }

    fn record_class_reads(
        &mut self,
        reader: InstanceId,
        observed: BuiltinRead,
        matches: impl Fn(&str) -> bool,
    ) {
        for class in self.index.classes.values() {
            for &(name, template) in &class.statics {
                if matches(name) {
                    observe(&mut self.static_readers[template], reader, observed);
                }
            }
            for &(name, kind, template) in &class.members {
                if kind == MemberKind::Method && matches(name) {
                    observe(&mut self.static_readers[template], reader, observed);
                }
            }
        }
    }

    /// Records that `reader` reads numeric-named class methods/statics (such as `"7"` or `"NaN"`).
    pub(super) fn record_numeric_class_reads(&mut self, reader: InstanceId, observed: BuiltinRead) {
        self.record_class_reads(reader, observed, |name| name.parse::<f64>().is_ok());
    }

    /// Records that `reader` reads the built-in functions the computed key `index` of type `key`
    /// can name: the row of a well-known symbol, none for an index, the names of a string literal
    /// or a union of them, every symbol row for another symbol, and any for another key.
    ///
    /// Another key read in `runtime.ts` names none: the module reads such keys only from
    /// enumerable own properties and replacer lists. A built-in is installed non-enumerable and
    /// becomes enumerable only through a definition, which reads the key it names
    /// ([Self::observe_reflectively]), and `JSON.stringify` reads the names of its replacer list
    /// where it is called ([Self::read_listed_keys]).
    pub(super) fn read_key(&mut self, reader: InstanceId, index: &Expr, key: Ty) {
        self.record_key(reader, index, key, BuiltinRead::Exact);
    }

    /// Records that `reader` observes whether the built-in members the computed key `index` of
    /// type `key` can name are installed, as [Self::read_key] selects them.
    pub(super) fn observe_key(&mut self, reader: InstanceId, index: &Expr, key: Ty) {
        self.record_key(reader, index, key, BuiltinRead::Presence);
    }

    fn record_key(&mut self, reader: InstanceId, index: &Expr, key: Ty, observed: BuiltinRead) {
        if let Expr::WellKnownSymbol(symbol) = index {
            return self.record_builtin_reads(reader, observed, true, Homes::ALL, |key| {
                key.symbol_named(symbol)
            });
        }
        // A literal key's value is a widened string (see [Self::literal_type]).
        if let Expr::String(name) = index {
            self.note_function_meta_name(name);
            return self
                .record_builtin_reads(reader, observed, true, Homes::ALL, |key| key.named(name));
        }
        if self.is_index(key) {
            self.record_numeric_class_reads(reader, observed);
            return;
        }
        if let Some(names) = self.literal_names(key) {
            let ctx = self.ctx;
            for &name in &names {
                self.note_function_meta_name(name.get(ctx).as_str());
            }
            self.record_builtin_reads(reader, observed, true, Homes::ALL, |key| {
                names.iter().any(|&name| key.named(name.get(ctx).as_str()))
            });
        } else if key == Ty::SYMBOL {
            self.record_builtin_reads(reader, observed, true, Homes::ALL, |key| key.is_symbol());
        } else if !self.reads_enumerable_keys(reader) {
            self.read_any_key(reader, observed);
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
            BuiltinRead::Exact
        } else {
            BuiltinRead::Wildcard
        };
        self.record_builtin_reads(reader, observed, false, Homes::ALL, |key| match key {
            BuiltinKey::Getter(name) => selected(name),
            BuiltinKey::Name(name) => name == "__proto__" && selected(name),
            BuiltinKey::Field(_) | BuiltinKey::Symbol(_) | BuiltinKey::SymbolGetter(_) => false,
        });
    }

    /// Records that `reader` observes, as `observed` caps, every built-in member under a key it
    /// does not name.
    fn read_any_key(&mut self, reader: InstanceId, observed: BuiltinRead) {
        self.facts.reads_function_name = true;
        self.facts.reads_function_length = true;
        self.record_builtin_reads(
            reader,
            observed.min(BuiltinRead::Wildcard),
            false,
            Homes::ALL,
            |_| true,
        );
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
    /// lists only for enumerable own properties and replacer lists (see [Self::read_key]): a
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
            self.facts.mutates_dynamic = true;
        }
    }

    pub(super) fn is_index(&self, key: Ty) -> bool {
        matches!(
            self.types.kind(key),
            TyKind::Number | TyKind::NumberLiteral(_) | TyKind::Int32 | TyKind::Integer(_)
        )
    }

    /// Records that a value reaches `home` and that the runtime reads each of its built-in
    /// functions: the iteration protocol calls a generator's methods without naming them.
    pub(super) fn read_home(&mut self, reader: InstanceId, home: Home) {
        self.record_home_read(reader, BuiltinRead::Exact, home);
    }

    pub(super) fn record_home_read(
        &mut self,
        reader: InstanceId,
        observed: BuiltinRead,
        home: Home,
    ) {
        self.facts.homes.insert(Homes::of(&[home]));
        for (template, first) in self.index.builtins().zip(&mut self.builtin_readers) {
            if let TemplateKind::Builtin(builtin) = self.index.view(template).kind
                && builtin.home == home
            {
                observe(first, reader, observed);
            }
        }
    }

    /// The built-in functions `op` observes. `operands` are its evaluated operands, or `None`
    /// when a boxed built-in function calls it with any. A descriptor of a key carries the value
    /// of the property it names and a definition of a key keeps the attributes and the value it
    /// omits, so each reads its key as a computed read does, and a key test or a deletion shows
    /// whether a member is installed ([BuiltinRead::Presence]); a definition of several reads the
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
                let observed = if matches!(op, JsonHasProperty | JsonReflectDelete) {
                    BuiltinRead::Presence
                } else {
                    BuiltinRead::Exact
                };
                match second.flatten() {
                    Some((index, key)) => self.record_key(reader, index, key, observed),
                    None => self.read_any_key(reader, observed),
                }
            }
            JsonDefineProperties | JsonCreateWith => match second {
                Some(None) => {}
                Some(Some((_, properties))) => self.read_fields(reader, properties),
                None => self.record_builtin_reads(
                    reader,
                    BuiltinRead::Wildcard,
                    false,
                    Homes::ALL,
                    |_| true,
                ),
            },
            JsonNames if lists => {
                self.facts.reads_function_name = true;
                self.facts.reads_function_length = true;
                self.read_builtins(reader, |key| !key.is_symbol());
            }
            JsonSymbols if lists => {
                self.read_builtins(reader, |key| key.is_symbol());
            }
            JsonOwnKeys | JsonDescriptors if lists => {
                self.facts.reads_function_name = true;
                self.facts.reads_function_length = true;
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
                self.facts.shows_descriptors = true;
            }
            JsonIsExtensible | JsonIsSealed | JsonIsFrozen if dynamic_target => {
                self.facts.tests_integrity = true;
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
            self.request_init_runtime(Runtime::StackAccessors)?;
        }
        if op == JsonGetPrototype {
            self.facts.reads_prototype = true;
        }
        let receiver = target.unwrap_or(Ty::DYNAMIC);
        if op == JsonSetPrototype && self.observes_property_write(reader, receiver) {
            self.mark_mutates_then();
            self.note_iterator_write(receiver);
        }
        if matches!(
            op,
            JsonDefineProperty | JsonDefineProperties | JsonReflectDelete
        ) && self.observes_property_write(reader, receiver)
        {
            let (index, key) = second.flatten().unzip();
            self.note_then_write_key(key.unwrap_or(Ty::DYNAMIC));
            self.note_symbol_key(
                reader,
                target.unwrap_or(Ty::DYNAMIC),
                index,
                key.unwrap_or(Ty::DYNAMIC),
            );
            if target.is_none_or(|t| t == Ty::DYNAMIC || self.types.has_func(t)) {
                // The target is an argument of a reflective operation, so it reaches dynamic code.
                if let Some((_, key)) = second.flatten() {
                    self.note_call_or_apply_write_key(key);
                } else {
                    self.mark_mutates_call_or_apply();
                }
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
                self.facts.reads_function_name = true;
                self.facts.reads_function_length = true;
                self.read_builtins(reader, |_| true);
            }
        }
    }

    /// The built-in members installed without a boxed function at a home that dynamic values
    /// reach: those that readers observe only as [BuiltinRead::Presence], and data properties.
    /// A member that a boxed arm of a `live` instance installs with its value needs no
    /// placeholder, and a constructor's own member needs one only where the constructor holds
    /// its value, the one way code reaches it.
    pub(super) fn present_builtins(&self, live: &BitSet) -> Vec<&'static Builtin> {
        let homes = self.facts.homes;
        let valued: Vec<&Builtin> = (self.boxed.iter())
            .filter(|arm| live.contains(arm.target.index()))
            .filter_map(|arm| match self.index.view(arm.identity.template).kind {
                TemplateKind::Builtin(builtin) => Some(builtin),
                _ => None,
            })
            .collect();
        let holds = |home: Home| {
            home.constructor().is_none_or(|name| {
                (valued.iter()).any(|b| b.home == Home::Global && b.key.named(name))
            })
        };
        (self.index.builtins().zip(&self.builtin_readers))
            .filter_map(
                |(template, reader)| match (self.index.view(template).kind, reader) {
                    (TemplateKind::Builtin(builtin), Some((_, observed)))
                        if builtin.homes().intersects(homes)
                            && (*observed == BuiltinRead::Presence || builtin.data().is_some()) =>
                    {
                        Some(builtin)
                    }
                    _ => None,
                },
            )
            .filter(|&present| {
                !valued.iter().any(|&b| std::ptr::eq(b, present))
                    && std::iter::once(present.home)
                        .chain(present.also.iter().copied())
                        .all(holds)
            })
            .collect()
    }

    /// The class methods that readers observe only as [BuiltinRead::Presence].
    pub(super) fn present_methods(&self) -> BitSet {
        let mut present = BitSet::default();
        for (template, reader) in self.static_readers.iter_enumerated() {
            if matches!(reader, Some((_, BuiltinRead::Presence))) {
                present.insert(template.index());
            }
        }
        present
    }

    /// The row that boxes the class method `template` for the first reader of its value.
    fn method_row(&self, template: TemplateId) -> Option<(TemplateId, InstanceId, BuiltinRead)> {
        let (reader, observed) = self.static_readers[template]?;
        (observed != BuiltinRead::Presence).then_some((template, reader, BuiltinRead::Exact))
    }

    /// Boxes each built-in function whose name a dynamic value reads and whose home dynamic
    /// values reach, and each such static method of a class whose constructor is a dynamic
    /// value. These facts only grow, so the order in which they arrive does not matter.
    pub(super) fn activate_builtins(&mut self) -> Result<()> {
        if self.facts.shows_descriptors && self.facts.reads_prototype {
            // A descriptor of a built-in prototype's configurable data property shows the getter
            // and setter that `runtime.ts` makes before the built-ins are frozen.
            self.request_init_runtime(Runtime::Overrides)?;
        }
        loop {
            if self.facts.reads_constructor && self.facts.mutates_dynamic {
                for (&cid, class) in &self.index.classes {
                    if class
                        .identity_template()
                        .is_some_and(|template| self.facts.dynamic.contains(template.index()))
                    {
                        self.facts.escape_constructor(self.index, cid);
                    }
                }
            }
            let homes = self.facts.homes;
            let mut rows: Vec<_> = self
                .index
                .builtins()
                .zip(&self.builtin_readers)
                .filter_map(|(template, &reader)| match self.index.view(template).kind {
                    TemplateKind::Builtin(builtin) if builtin.homes().intersects(homes) => {
                        let (reader, observed) = reader?;
                        // A wildcard reaches a method body through a boxed call. Evaluating it
                        // earlier would let its own callback calls activate the whole dispatcher.
                        let callable = observed == BuiltinRead::Exact
                            || (observed == BuiltinRead::Wildcard && self.facts.has_boxed_call);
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
                if self.facts.escaped_constructors.contains(cid.0 as usize)
                    || (self.facts.reads_constructor && dynamic)
                {
                    rows.extend(
                        class
                            .statics
                            .iter()
                            .filter_map(|&(_, t)| self.method_row(t)),
                    );
                }
                if dynamic {
                    rows.extend(class.members.iter().filter_map(|&(_, kind, template)| {
                        (kind == MemberKind::Method).then(|| self.method_row(template))?
                    }));
                }
            }
            let before = self.facts.homes;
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
            if self.facts.homes == before {
                break;
            }
        }
        Ok(())
    }
}

/// Records that `reader` observes `observed` of a built-in member that `first` records the first
/// reader of, which becomes `reader` when it observes more.
fn observe(
    first: &mut Option<(InstanceId, BuiltinRead)>,
    reader: InstanceId,
    observed: BuiltinRead,
) {
    if first.is_none_or(|(_, prior)| observed > prior) {
        *first = Some((reader, observed));
    }
}
