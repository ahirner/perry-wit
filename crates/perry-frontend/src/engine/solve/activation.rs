//! Built-in function reading, reflective observation, and activation.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn mark_mutates_call_or_apply(&mut self) {
        if !self.facts.mutates_call_or_apply {
            self.facts.mutates_call_or_apply = true;
            self.facts.mark(Fact::MutatesCallOrApply);
        }
    }

    pub(super) fn note_call_or_apply_write_key(&mut self, key: Ty) {
        if self.is_index(key) || key == Ty::SYMBOL {
            return;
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
    }

    /// Marks that an iterator protocol entry (`Symbol.iterator` or prototype) may be mutated or
    /// deleted, waking all array-iteration consumers so they infer `Ty::DYNAMIC` elements.
    pub(super) fn mark_mutates_iterator(&mut self) -> Result<()> {
        if !self.facts.mutates_iterator {
            self.facts.mutates_iterator = true;
            self.facts.mark(Fact::MutatesIterator);
        }
        Ok(())
    }

    /// Whether `ty` is an explicit array, `Map`, or `Set` (not an arbitrary dynamic object).
    pub(super) fn type_is_typed_iterable(&self, ty: Ty) -> bool {
        self.types
            .alternatives(&ty)
            .iter()
            .any(|&a| match self.types.kind(a) {
                TyKind::Array(_)
                | TyKind::Tuple(_)
                | TyKind::Cell {
                    kind: CellKind::Array | CellKind::LocalArray,
                    ..
                } => true,
                TyKind::Named(name) | TyKind::Generic { base: name, .. } => {
                    matches!(name.get(self.ctx).as_str(), "Map" | "Set")
                }
                _ => false,
            })
    }

    /// Whether `source` passed to `Object.assign(target, source)` can carry an own enumerable
    /// `Symbol.iterator` property. Fresh plain string-keyed object literals and primitives cannot.
    pub(super) fn source_may_write_iterator(&self, expr: &'h Expr, source: Ty) -> bool {
        if hir_compat::object_literal_pairs(expr, self.index.expressions.literal(expr)).is_some() {
            return false;
        }
        self.types.alternatives(&source).iter().any(|&a| {
            !matches!(
                self.types.kind(a),
                TyKind::Number
                    | TyKind::NumberLiteral(_)
                    | TyKind::Int32
                    | TyKind::Integer(_)
                    | TyKind::String
                    | TyKind::Literal(_)
                    | TyKind::Boolean
                    | TyKind::BooleanLiteral(_)
                    | TyKind::BigInt
                    | TyKind::Null
                    | TyKind::Void
            )
        })
    }

    /// Whether mutating a symbol property on `target` can affect an array, `Map`, `Set`, or
    /// shared prototype chain. Plain closed object literals and non-iterable class instances
    /// cannot mutate `Array.prototype[Symbol.iterator]`, and an isolated dynamic target can only
    /// reach a built-in prototype or typed iterable if one has been exposed or escaped.
    pub(super) fn target_may_affect_iterators(&mut self, reader: InstanceId, target: Ty) -> bool {
        if self.type_is_typed_iterable(target) {
            return true;
        }
        let may_be_dynamic_or_proto = self.types.alternatives(&target).iter().any(|&a| {
            !matches!(
                self.types.kind(a),
                TyKind::Object { .. }
                    | TyKind::ClassInst(_)
                    | TyKind::Number
                    | TyKind::NumberLiteral(_)
                    | TyKind::Int32
                    | TyKind::Integer(_)
                    | TyKind::String
                    | TyKind::Literal(_)
                    | TyKind::Boolean
                    | TyKind::BooleanLiteral(_)
                    | TyKind::BigInt
                    | TyKind::Null
                    | TyKind::Void
            )
        });
        if !may_be_dynamic_or_proto {
            return false;
        }
        self.subscriptions.read(reader, Fact::ExposesBuiltinProto);
        self.subscriptions.read(reader, Fact::IterableEscaped);
        self.facts.exposes_builtin_proto || self.facts.iterable_escaped
    }

    /// The element type produced by iterating `ty` in `reader`. When an iterator protocol entry
    /// may have been replaced or deleted, array/Map/Set sources yield `Ty::DYNAMIC` unless their
    /// elements are Promises (which cannot be boxed into dynamic JSON without losing settlement).
    pub(super) fn iterated_element_of(&mut self, reader: InstanceId, ty: Ty) -> Option<Ty> {
        let elem = builtins::iterated_element(self.ctx, self.types, ty);
        let is_promise = elem.is_some_and(|e| {
            let inner = self.types.strip_nullish(e).0;
            self.types.is_promise_ty(inner)
        });
        if ty == Ty::DYNAMIC || ty == Ty::OPEN {
            let _ = self.demand_iter_runtime(reader);
        }
        if self.type_may_be_iterable_override(ty) && !is_promise {
            self.subscriptions.read(reader, Fact::MutatesIterator);
            if self.facts.mutates_iterator {
                self.make_dynamic(ty);
                let _ = self.demand_iter_runtime(reader);
                return Some(Ty::DYNAMIC);
            }
        }
        elem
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
        self.record_builtin_reads(reader, true, read);
    }

    fn read_builtins_wildcard(&mut self, reader: InstanceId, read: impl Fn(BuiltinKey) -> bool) {
        self.record_builtin_reads(reader, false, read);
    }

    fn record_builtin_reads(
        &mut self,
        reader: InstanceId,
        exact: bool,
        read: impl Fn(BuiltinKey) -> bool,
    ) {
        if read(BuiltinKey::Name("constructor")) {
            self.facts.reads_constructor = true;
        }
        if exact && !self.reads_enumerable_keys(reader) && read(BuiltinKey::Symbol("toStringTag")) {
            self.facts.reads_to_string_tag = true;
        }
        let reads_to_string = read(BuiltinKey::Name("toString"));
        for (template, first) in self.index.builtins().zip(&mut self.builtin_readers) {
            if let TemplateKind::Builtin(builtin) = self.index.view(template).kind
                && (builtin.matches(&read)
                    || (reads_to_string && builtin.key.symbol_named("toStringTag")))
                && first.is_none_or(|(_, prior_exact)| exact && !prior_exact)
            {
                *first = Some((reader, exact));
            }
        }
        self.record_class_reads(reader, |name| read(BuiltinKey::Name(name)));
    }

    fn record_class_reads(&mut self, reader: InstanceId, matches: impl Fn(&str) -> bool) {
        for class in self.index.classes.values() {
            for &(name, template) in &class.statics {
                let first = &mut self.static_readers[template];
                if first.is_none() && matches(name) {
                    *first = Some(reader);
                }
            }
            for &(name, kind, template) in &class.members {
                if kind == MemberKind::Method {
                    let first = &mut self.static_readers[template];
                    if first.is_none() && matches(name) {
                        *first = Some(reader);
                    }
                }
            }
        }
    }

    /// Records that `reader` reads numeric-named class methods/statics (such as `"7"` or `"NaN"`).
    pub(super) fn record_numeric_class_reads(&mut self, reader: InstanceId) {
        self.record_class_reads(reader, |name| name.parse::<f64>().is_ok());
    }

    /// Records that `reader` reads the built-in functions the computed key `index` of type `key`
    /// can name: the row of a well-known symbol, none for an index, the names of a string literal
    /// or a union of them, every symbol row for another symbol, and any for another key.
    ///
    /// Another key read in `runtime.ts` names none: the module reads such keys only from
    /// enumerable own properties and replacer lists. A built-in is installed non-enumerable and
    /// becomes enumerable only through a definition, which reads the key it names
    /// ([Self::observe_reflectively]), and `JSON.stringify` reads the names of its replacer list
    /// where it is called.
    pub(super) fn read_key(&mut self, reader: InstanceId, index: &Expr, key: Ty) {
        if let Expr::WellKnownSymbol(symbol) = index {
            return self.read_builtins(reader, |key| key.symbol_named(symbol));
        }
        if self.is_index(key) {
            self.record_numeric_class_reads(reader);
            return;
        }
        let names: Option<Vec<_>> = (self.types.alternatives(&key).iter())
            .map(|&alternative| match self.types.kind(alternative) {
                TyKind::Literal(name) => Some(name),
                _ => None,
            })
            .collect();
        if let Some(names) = names {
            let ctx = self.ctx;
            for &name in &names {
                self.note_function_meta_name(name.get(ctx).as_str());
            }
            self.read_builtins(reader, |key| {
                names.iter().any(|&name| key.named(name.get(ctx).as_str()))
            });
        } else if key == Ty::SYMBOL {
            self.read_builtins(reader, |key| key.is_symbol());
        } else if !self.reads_enumerable_keys(reader) {
            self.facts.reads_function_name = true;
            self.facts.reads_function_length = true;
            self.read_builtins_wildcard(reader, |_| true);
        }
    }

    /// Whether `reader` is a `runtime.ts` function, which reads computed keys and key lists only
    /// for enumerable own properties and replacer lists (see [Self::read_key]).
    pub(super) fn reads_enumerable_keys(&self, reader: InstanceId) -> bool {
        crate::modules::in_runtime(&self.index.view(self.instances[reader].template).name)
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
        self.record_home_read(reader, true, home);
    }

    fn record_home_read(&mut self, reader: InstanceId, exact: bool, home: Home) {
        self.facts.homes.insert(Homes::of(&[home]));
        for (template, first) in self.index.builtins().zip(&mut self.builtin_readers) {
            if let TemplateKind::Builtin(builtin) = self.index.view(template).kind
                && builtin.home == home
                && first.is_none_or(|(_, prior_exact)| exact && !prior_exact)
            {
                *first = Some((reader, exact));
            }
        }
    }

    /// The built-in functions `op` observes. `operands` are its evaluated operands, or `None`
    /// when a boxed built-in function calls it with any. A descriptor of a key carries the value
    /// of the property it names, a key test shows whether it is installed, and a definition of a
    /// key keeps the attributes it omits, so each reads its key as a computed read does; a
    /// definition of several reads the names its properties object holds. Own key lists show
    /// the installed names, symbols, or both. An installed descriptor or prototype stores any
    /// value where conversions look.
    pub(super) fn observe_reflectively(
        &mut self,
        reader: InstanceId,
        op: perry_mir::Intrinsic,
        operands: Option<&[(&Expr, Ty)]>,
    ) -> Result<()> {
        use perry_mir::Intrinsic::{
            JsonCreate, JsonDefineProperties, JsonDefineProperty, JsonDescriptor, JsonDescriptors,
            JsonHasProperty, JsonNames, JsonOwnKeys, JsonSetPrototype, JsonSymbols,
        };
        let second = operands.map(|operands| operands.get(1).copied());
        let lists = !self.reads_enumerable_keys(reader);
        match op {
            JsonDescriptor | JsonHasProperty | JsonDefineProperty => match second.flatten() {
                Some((index, key)) => self.read_key(reader, index, key),
                None => {
                    self.facts.reads_function_name = true;
                    self.facts.reads_function_length = true;
                    self.read_builtins_wildcard(reader, |_| true);
                }
            },
            JsonDefineProperties | JsonCreate => match second {
                Some(None) => {}
                Some(Some((_, properties))) => self.read_fields(reader, properties),
                None => self.read_builtins_wildcard(reader, |_| true),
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
        if op == perry_mir::Intrinsic::JsonGetPrototype && !self.reads_enumerable_keys(reader) {
            self.mark_exposes_builtin_proto();
        }
        if op == JsonSetPrototype {
            self.subscriptions.read(reader, Fact::ExposesBuiltinProto);
            self.subscriptions.read(reader, Fact::IterableEscaped);
            // Mutating a prototype affects typed iterables only if a built-in prototype was
            // exposed, an iterable escaped to dynamic, or the target itself is a typed iterable.
            let affects = operands.is_none_or(|ops| {
                self.facts.exposes_builtin_proto
                    || self.facts.iterable_escaped
                    || ops
                        .first()
                        .is_none_or(|&(_, t)| self.type_is_typed_iterable(t))
            });
            if affects {
                self.mark_mutates_iterator()?;
            }
        }
        if matches!(op, JsonDefineProperty | JsonDefineProperties)
            && !self.reads_enumerable_keys(reader)
        {
            let symbol_key = match second.flatten() {
                Some((index, key)) => match index {
                    Expr::WellKnownSymbol(name) => *name == "iterator",
                    _ => key == Ty::SYMBOL || key == Ty::DYNAMIC || key == Ty::OPEN,
                },
                None => true,
            };
            let target_ok = match operands.and_then(|ops| ops.first()) {
                Some(&(_, t)) => self.target_may_affect_iterators(reader, t),
                None => true,
            };
            if symbol_key && target_ok {
                self.mark_mutates_iterator()?;
            }
            let target_may_be_func = operands.is_none_or(|ops| {
                ops.first()
                    .is_none_or(|&(_, t)| t == Ty::DYNAMIC || self.types.has_func(t))
            });
            if target_may_be_func {
                if let Some((_, key)) = second.flatten() {
                    self.note_call_or_apply_write_key(key);
                } else {
                    self.mark_mutates_call_or_apply();
                }
            }
        }
        if matches!(
            op,
            JsonDefineProperty | JsonDefineProperties | JsonCreate | JsonSetPrototype
        ) {
            if op != JsonCreate && !self.reads_enumerable_keys(reader) {
                self.mark_mutates_dynamic();
            }
            self.place(Ty::DYNAMIC)?;
        }
        if let Some(rt) = Runtime::for_intrinsic(op) {
            self.demand_guest_runtime(reader, rt)?;
        }
        if op == perry_mir::Intrinsic::JsonDisplay {
            self.demand_guest_runtime(reader, Runtime::ToPrimitive)?;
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

    /// Boxes each built-in function whose name a dynamic value reads and whose home dynamic
    /// values reach, and each such static method of a class whose constructor is a dynamic
    /// value. These facts only grow, so the order in which they arrive does not matter.
    pub(super) fn activate_builtins(&mut self) -> Result<()> {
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
                        let (reader, exact) = reader?;
                        Some((template, reader, exact))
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
                    rows.extend(class.statics.iter().filter_map(|&(_, template)| {
                        Some((template, self.static_readers[template]?, true))
                    }));
                }
                if dynamic {
                    rows.extend(class.members.iter().filter_map(|&(_, kind, template)| {
                        (kind == MemberKind::Method)
                            .then(|| Some((template, self.static_readers[template]?, true)))
                            .flatten()
                    }));
                }
            }
            let before = self.facts.homes;
            let mut extra = Vec::new();
            for &(template, reader, exact) in &rows {
                if let TemplateKind::Builtin(builtin) = self.index.view(template).kind {
                    use crate::engine::boundary::BoxedBuiltin::*;
                    let needed: &[Home] = match builtin.action {
                        ArrayIterator(_) | BytesIterator(_) => {
                            &[Home::ArrayIteratorPrototype, Home::IteratorPrototype]
                        }
                        StringIterator => &[Home::StringIteratorPrototype, Home::IteratorPrototype],
                        CollectionIterator => {
                            &[Home::CollectionIteratorPrototype, Home::IteratorPrototype]
                        }
                        _ if builtin.home == Home::GeneratorPrototype => &[Home::IteratorPrototype],
                        _ => &[],
                    };
                    for &home in needed {
                        extra.push((reader, exact, home));
                    }
                }
            }
            for (reader, exact, home) in extra {
                self.record_home_read(reader, exact, home);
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
