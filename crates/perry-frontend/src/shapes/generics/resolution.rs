use super::*;

use crate::engine::types::{ClassInstId, ObjectProp, PropertiesId};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnionFamily {
    Aggregate,
    Scalar,
    Boxed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Query {
    Union,
    Keys,
    Record,
}

impl Query {
    fn aliases_only(self) -> bool {
        matches!(self, Self::Union | Self::Keys)
    }
}

pub(crate) struct Resolver<'a, 'h> {
    ctx: &'a Context,
    decls: &'a Declarations<'h>,
    pub(crate) types: &'a mut TypeTable,
    reads_class_fields: bool,
    symbolic: bool,
    native_base: Option<perry_mir::ValueKind>,
}

impl<'a, 'h> Resolver<'a, 'h> {
    pub(crate) fn new(
        ctx: &'a Context,
        decls: &'a Declarations<'h>,
        types: &'a mut TypeTable,
    ) -> Self {
        Self {
            ctx,
            decls,
            types,
            reads_class_fields: false,
            symbolic: false,
            native_base: None,
        }
    }

    pub(crate) fn application(
        &mut self,
        declaration: Declaration<'h>,
        written: InstanceKey,
        depth: usize,
    ) -> Result<Application> {
        let (base, args) = written;
        // Inherited fields are resolved recursively. A cached parent must respect the caller's depth budget.
        let cacheable = !self.symbolic
            && (depth == 0
                || !matches!(declaration, Declaration::Interface(i) if !i.extends.is_empty()));
        if cacheable && let Some(&app) = self.types.applications.get(&written) {
            self.reads_class_fields |= app.reads_class_fields;
            self.native_base = self.native_base.or(app.native_base);
            return Ok(app);
        }
        // The first specialization can share the class name. Explicit arguments
        // apply to the source declaration, whose fields still refer to its parameters.
        let declaration = match declaration {
            Declaration::Class(ClassShape::Instance(instance))
                if !self.types.ty_slice(args).is_empty() =>
            {
                Declaration::Class(ClassShape::Source(instance.declaration))
            }
            _ => declaration,
        };
        let bindings = declaration.bind(
            self.ctx,
            base.get(self.ctx),
            self.types,
            args,
            self.symbolic,
        )?;
        let key = if bindings.len() == self.types.ty_slice(args).len() {
            written
        } else {
            let defaults = bindings.iter().map(|&(_, ty)| ty).collect::<Vec<_>>();
            (base, self.types.type_list(&defaults))
        };
        let app = if cacheable
            && key != written
            && let Some(&app) = self.types.applications.get(&key)
        {
            app
        } else {
            let mut nested = Resolver::new(self.ctx, self.decls, self.types);
            nested.symbolic = self.symbolic;
            let ty = nested.expand(declaration, &bindings, depth + 1)?;
            let reads_class_fields =
                matches!(declaration, Declaration::Class(_)) || nested.reads_class_fields;
            Application {
                key,
                ty,
                reads_class_fields,
                native_base: nested.native_base,
            }
        };
        self.reads_class_fields |= app.reads_class_fields;
        self.native_base = self.native_base.or(app.native_base);
        if cacheable {
            self.types.applications.insert(written, app);
            if key != written {
                self.types.applications.insert(key, app);
            }
        }
        Ok(app)
    }

    fn expand(
        &mut self,
        declaration: Declaration<'h>,
        bindings: &[(TypeName, Ty)],
        depth: usize,
    ) -> Result<Ty> {
        let mut expansion = Expansion {
            remaining: ARGUMENT_LIMIT,
            symbolic: self.symbolic,
        };
        let interface = match declaration {
            Declaration::Alias(alias) => {
                return expansion.substitute(self.ctx, self.types, &alias.ty, bindings);
            }
            Declaration::Class(class) => {
                expansion.remaining = usize::MAX;
                let fields = class
                    .fields()
                    .map(|(field, solved)| {
                        let ty = match solved {
                            Some(ty) => ty,
                            None => {
                                expansion.substitute(self.ctx, self.types, &field.ty, bindings)?
                            }
                        };
                        Ok(self.types.property(&field.name, ty, false))
                    })
                    .collect::<Result<Vec<_>>>()?;
                return Ok(self.types.object(&fields, None));
            }
            Declaration::Interface(interface) => interface,
        };
        let mut properties: Vec<ObjectProp> = Vec::new();
        let mut index = None;
        let mut merge = |field: ObjectProp| {
            if let Some(existing) = properties.iter_mut().find(|p| p.name == field.name) {
                *existing = field;
            } else {
                properties.push(field);
            }
        };
        let unresolved = || {
            diag!(
                codes::UNSUPPORTED_TYPE,
                "failed to resolve inherited properties of interface {}",
                interface.name
            )
        };
        for parent in &interface.extends {
            let parent = expansion
                .substitute(self.ctx, self.types, parent, bindings)
                .map_err(|_| unresolved())?;
            if let TyKind::Named(name) = self.types.kind(parent)
                && self.decls.unshadowed(name)
                && perry_mir::ValueKind::builtin(name.get(self.ctx))
                    == Some(perry_mir::ValueKind::Exception)
            {
                for name in ["name", "message", "stack"] {
                    merge(self.types.property(name, Ty::STRING, name == "stack"));
                }
                self.native_base = Some(perry_mir::ValueKind::Exception);
                continue;
            }
            let (parent, _) = self
                .resolve(parent, Query::Record, depth)
                .ok_or_else(unresolved)?;
            if interface.extends.len() == 1
                && interface.properties.is_empty()
                && matches!(
                    self.types.kind(parent),
                    TyKind::Array(_) | TyKind::Object { .. }
                )
            {
                return Ok(parent);
            }
            let TyKind::Object {
                props,
                index: inherited,
            } = self.types.kind(parent)
            else {
                return Err(unresolved());
            };
            if let Some(inherited) = inherited {
                ensure_unsupported!(
                    index.is_none_or(|value| value == inherited),
                    "inherited index signatures must have the same value type"
                );
                index = Some(inherited);
            }
            for &field in self.types.object_slice(props) {
                merge(field);
            }
        }
        for field in &interface.properties {
            let ty = expansion
                .substitute(self.ctx, self.types, &field.ty, bindings)
                .map_err(|_| unresolved())?;
            merge(self.types.property(&field.name, ty, field.optional));
        }
        Ok(self.types.object(&properties, index))
    }

    fn named(
        &mut self,
        base: TypeName,
        args: Option<TypeListId>,
        query: Query,
        depth: usize,
    ) -> Option<(Ty, usize)> {
        if depth >= RESOLUTION_DEPTH {
            return None;
        }
        let Some(declaration) = self.decls.declaration(base) else {
            if matches!(query, Query::Record | Query::Union)
                && args.is_none()
                && let Some(value) = self.decls.foreign_type(self.ctx, base)
            {
                let ty =
                    self.types
                        .wit_type(self.ctx, value, crate::engine::types::WitView::Definition);
                let union = matches!(self.types.kind(ty), TyKind::Union(_));
                return (query == Query::Record || union).then_some((ty, depth));
            }
            if !query.aliases_only()
                && self.decls.unshadowed(base)
                && matches!(base.get(self.ctx).as_str(), "Array" | "ReadonlyArray")
                && let Some(args) = args
                && let &[element] = self.types.ty_slice(args)
            {
                return Some((self.types.array(element), depth));
            }
            let arguments = args.map_or_else(Vec::new, |args| self.types.ty_slice(args).to_vec());
            return self.utility(base.get(self.ctx), &arguments, query, depth);
        };
        if query.aliases_only()
            && !(matches!(declaration, Declaration::Alias(_))
                && (args.is_some() || declaration.parameters().is_empty()))
        {
            return None;
        }
        let args = args.unwrap_or_else(|| self.types.type_list(&[]));
        let target = self.application(declaration, (base, args), depth).ok()?.ty;
        if matches!(declaration, Declaration::Class(_)) {
            return Some((target, depth));
        }
        let union = matches!(self.types.kind(target), TyKind::Union(_));
        let native = (self.types.kind(target).nominal())
            .is_some_and(|(name, _)| self.decls.unshadowed(name));
        let resolved = match self.resolve(target, query, depth + 1) {
            None if native && query == Query::Record => (target, depth),
            resolved => resolved?,
        };
        // Flatten aliases only when they expose a union or a utility expansion.
        (query != Query::Union || union || resolved.0 != target).then_some(resolved)
    }

    fn resolve(&mut self, ty: Ty, query: Query, depth: usize) -> Option<(Ty, usize)> {
        let kind = self.types.kind(ty);
        if let Some((id, args)) = kind.nominal() {
            return self
                .named(id, args, query, depth)
                .or_else(|| (query == Query::Union).then_some((ty, depth)));
        }
        Some((ty, depth))
    }

    /// Free variables belong to the caller. Their expansions cannot enter the concrete cache.
    pub(crate) fn pattern(mut self, ty: Ty) -> Option<Ty> {
        self.symbolic = true;
        self.structure(ty)
    }

    pub(crate) fn structure(&mut self, ty: Ty) -> Option<Ty> {
        Some(self.resolve(ty, Query::Record, 0)?.0)
    }

    /// Expanding an alias must not erase the identity of a class or native object.
    pub(crate) fn plain(&mut self, ty: Ty) -> Option<Ty> {
        let shape = self.structure(ty)?;
        (!self.reads_class_fields && self.native_base.is_none()).then_some(shape)
    }

    pub(crate) fn typeof_tag(&mut self, member: Ty) -> Option<&'static str> {
        let layout = self.structure(member).unwrap_or(member);
        self.types.typeof_tag(self.ctx, layout)
    }

    pub(crate) fn boxed_member(&self, ty: Ty, reflective: impl Fn(ClassInstId) -> bool) -> bool {
        match self.types.kind(ty) {
            TyKind::ClassInst(id) => reflective(id),
            TyKind::Named(id) => self
                .decls
                .symbol(id)
                .is_some_and(|s| s.reflective.is_some()),
            TyKind::Generic { .. } => {
                crate::engine::builtins::generator(self.ctx, self.decls, self.types, ty).is_some()
            }
            TyKind::Symbol
            | TyKind::Dynamic
            | TyKind::ClassConstructor(_)
            | TyKind::Signature { .. } => true,
            _ => false,
        }
    }

    pub(crate) fn union_family(
        &mut self,
        members: &[Ty],
        reflective: impl Fn(ClassInstId) -> bool,
    ) -> UnionFamily {
        #[derive(PartialEq)]
        enum Storage {
            Value,
            Array,
            Tuple(Ty),
            Dictionary,
            Builtin(TypeName),
        }
        let mut storage = None;
        let mut result = UnionFamily::Aggregate;
        for &member in members {
            let layout = self.structure(member).unwrap_or(member);
            if self.native_base.is_some()
                || self.types.caught_reason(member).is_some()
                || members.len() > 1 && self.types.kind(layout).iterator_view(self.ctx).is_some()
                || self.boxed_member(member, &reflective)
                || layout != member && self.boxed_member(layout, &reflective)
            {
                return UnionFamily::Boxed;
            }
            let next = match self.types.kind(layout) {
                TyKind::Array(_) => Storage::Array,
                TyKind::Tuple(_) => Storage::Tuple(layout),
                TyKind::Object { index: Some(_), .. } => Storage::Dictionary,
                TyKind::Object { .. } => Storage::Value,
                TyKind::Named(name) | TyKind::Generic { base: name, .. }
                    if self.decls.unshadowed(name)
                        && perry_mir::ValueKind::builtin(name.get(self.ctx)).is_some() =>
                {
                    Storage::Builtin(name)
                }
                kind if kind.scalar().is_some()
                    || self
                        .types
                        .integer_domain(self.ctx, self.decls, member)
                        .is_some_and(|domain| domain.bits() <= 32) =>
                {
                    result = UnionFamily::Scalar;
                    Storage::Value
                }
                _ => continue,
            };
            if storage.as_ref().is_some_and(|old| *old != next) {
                return UnionFamily::Boxed;
            }
            storage = Some(next);
        }
        result
    }

    pub(crate) fn record(&mut self, ty: Ty, depth: usize) -> Option<PropertiesId> {
        let (ty, _) = self.resolve(ty, Query::Record, depth)?;
        self.types.closed_record(ty)
    }

    pub(crate) fn flatten(&mut self, members: &[Ty], depth: usize) -> Vec<Ty> {
        if depth >= RESOLUTION_DEPTH {
            return members.to_vec();
        }
        let mut out = Vec::new();
        self.members(members, Query::Union, depth, &mut out);
        out
    }

    fn members(
        &mut self,
        members: &[Ty],
        query: Query,
        depth: usize,
        out: &mut Vec<Ty>,
    ) -> Option<()> {
        for &member in members {
            let (target, resolved_depth) = self.resolve(member, query, depth)?;
            if resolved_depth < RESOLUTION_DEPTH
                && let TyKind::Union(nested) = self.types.kind(target)
            {
                let nested_ids = self.types.ty_slice(nested).to_vec();
                self.members(&nested_ids, query, resolved_depth + 1, out)?;
            } else if query == Query::Keys {
                self.literal(target)?;
                out.push(target);
            } else {
                out.push_unique(target);
            }
        }
        Some(())
    }

    fn literal(&self, ty: Ty) -> Option<&str> {
        if let TyKind::Literal(id) = self.types.kind(ty) {
            Some(id.get(self.ctx))
        } else {
            None
        }
    }

    fn matches(&mut self, member: Ty, pattern: Ty, depth: usize) -> bool {
        if depth >= RESOLUTION_DEPTH {
            return false;
        }
        if member == pattern || (self.literal(member).is_some() && pattern == Ty::STRING) {
            return true;
        }
        let (Some(member), Some(pattern)) = (
            self.record(member, depth + 1),
            self.record(pattern, depth + 1),
        ) else {
            return false;
        };
        let pattern = self.types.object_slice(pattern).to_vec();
        let member = self.types.object_slice(member).to_vec();
        !pattern.is_empty()
            && pattern.iter().all(|p| {
                member.iter().any(|m| {
                    p.name == m.name
                        && (!m.optional || p.optional)
                        && self.matches(m.ty, p.ty, depth + 1)
                })
            })
    }

    pub(crate) fn utility_type(
        &mut self,
        base: &str,
        arguments: &[Ty],
        depth: usize,
    ) -> Option<Ty> {
        if depth >= RESOLUTION_DEPTH {
            return None;
        }
        let members: Vec<Ty> = match (base, arguments) {
            ("NonNullable", [target]) => self
                .flatten(std::slice::from_ref(target), depth + 1)
                .into_iter()
                .filter(|m| m.absence().is_none())
                .collect(),
            ("Exclude" | "Extract", [target, selected]) => {
                let selected = self.flatten(std::slice::from_ref(selected), depth + 1);
                self.flatten(std::slice::from_ref(target), depth + 1)
                    .into_iter()
                    .filter(|&member| {
                        selected
                            .iter()
                            .any(|&candidate| self.matches(member, candidate, depth + 1))
                            == (base == "Extract")
                    })
                    .collect()
            }
            _ => return None,
        };
        Some(if members.is_empty() {
            Ty::NEVER
        } else {
            self.types.union(&members)
        })
    }

    pub(crate) fn utility(
        &mut self,
        base: &str,
        arguments: &[Ty],
        query: Query,
        depth: usize,
    ) -> Option<(Ty, usize)> {
        if matches!(base, "Exclude" | "Extract" | "NonNullable") {
            let target = self.utility_type(base, arguments, depth)?;
            return self.resolve(target, query, depth + 1);
        }
        if base == "WitInput" {
            let &[value] = arguments else {
                return None;
            };
            let resolved = self.resolve(value, query, depth + 1);
            let (shape, depth) = resolved.unwrap_or((value, depth + 1));
            let parts = self.types.wit_input_parts(self.ctx, shape);
            let union = matches!(self.types.kind(parts), TyKind::Union(_));
            let known = resolved.is_some() || parts != value;
            return (known && (query != Query::Union || union)).then_some((parts, depth));
        }
        if query.aliases_only() {
            return None;
        }
        if base == crate::hir_compat::INTERSECTION {
            let mut primitive = None;
            let mut records = Vec::with_capacity(arguments.len());
            for &arg in arguments {
                let (ty, _) = self.resolve(arg, Query::Record, depth + 1)?;
                let kind = self.types.kind(ty);
                if kind.scalar().is_some() || matches!(kind, TyKind::Symbol) {
                    primitive = Some(match primitive {
                        Some(previous) if self.types.covers_alternatives(ty, previous) => previous,
                        Some(previous) if !self.types.covers_alternatives(previous, ty) => {
                            return None;
                        }
                        _ => ty,
                    });
                } else {
                    records.push(self.types.closed_record(ty)?);
                }
            }
            if let Some(ty) = primitive {
                return Some((ty, depth));
            }
            let mut fields: Vec<ObjectProp> = Vec::new();
            for props in records {
                for &field in self.types.object_slice(props) {
                    if let Some(shared) = fields.iter_mut().find(|f| f.name == field.name) {
                        if self.types.covers_alternatives(shared.ty, field.ty) {
                            shared.ty = field.ty;
                        } else if !self.types.covers_alternatives(field.ty, shared.ty) {
                            return None;
                        }
                        shared.optional &= field.optional;
                        shared.readonly &= field.readonly;
                    } else {
                        fields.push(field);
                    }
                }
            }
            return Some((self.types.object(&fields, None), depth));
        }
        if base == "Record"
            && let &[key, value] = arguments
        {
            let keys = self.flatten(&[key], depth + 1);
            if keys.contains(&Ty::SYMBOL) {
                return Some((Ty::DYNAMIC, depth));
            }
            let mut fields = Vec::new();
            for key in keys {
                let TyKind::Literal(name) = self.types.kind(key) else {
                    return Some((self.types.object(&[], Some(value)), depth));
                };
                fields.push(self.types.property(name.get(self.ctx), value, false));
            }
            return Some((self.types.object(&fields, None), depth));
        }
        let (&inner, keys) = match (base, arguments) {
            ("Readonly" | "Partial" | "Required", [inner]) => (inner, None),
            ("Pick" | "Omit", [inner, keys]) => (inner, Some(keys)),
            _ => return None,
        };
        let mut selected = Vec::new();
        if let Some(keys) = keys {
            self.members(
                std::slice::from_ref(keys),
                Query::Keys,
                depth + 1,
                &mut selected,
            )?;
        }
        let (inner, _) = self.resolve(inner, Query::Record, depth + 1)?;
        if base == "Readonly" {
            return Some((inner, depth));
        }
        let TyKind::Object { props, mut index } = self.types.kind(inner) else {
            return None;
        };
        let mut properties = self.types.object_slice(props).to_vec();
        if base == "Pick"
            && let Some(value) = index.take()
        {
            for &key in &selected {
                if let TyKind::Literal(name) = self.types.kind(key)
                    && !properties
                        .iter()
                        .any(|field| self.types.name_str(field.name) == name.get(self.ctx))
                {
                    properties.push(self.types.property(name.get(self.ctx), value, false));
                }
            }
        }
        match base {
            "Partial" => {
                for field in &mut properties {
                    field.optional = true;
                }
            }
            "Required" => {
                for field in &mut properties {
                    field.optional = false;
                    if field.ty != Ty::VOID {
                        field.ty = self
                            .types
                            .exclude_absences(field.ty, crate::Absence::Undefined);
                    }
                }
            }
            "Pick" | "Omit" => properties.retain(|field| {
                selected
                    .iter()
                    .any(|key| self.literal(*key) == Some(self.types.name_str(field.name)))
                    == (base == "Pick")
            }),
            _ => {}
        }
        Some((self.types.object(&properties, index), depth))
    }

    pub(crate) fn property(&mut self, receiver: Ty, property: &str) -> Option<(Ty, bool)> {
        let (ty, depth) = self.resolve(receiver, Query::Record, 0)?;
        let TyKind::Union(arms) = self.types.kind(ty) else {
            return self.object_property(ty, property);
        };
        let arms = self.types.ty_slice(arms).to_vec();
        let mut result = Ty::BOTTOM;
        let mut optional = false;
        for arm in self.flatten(&arms, depth) {
            if arm.absence().is_some() {
                continue;
            }
            let (shape, _) = self.resolve(arm, Query::Record, depth)?;
            if !matches!(self.types.kind(shape), TyKind::Object { .. }) {
                return None;
            }
            if let Some((ty, missing)) = self.object_property(shape, property) {
                result = self.types.join(result, ty);
                optional |= missing;
            } else {
                optional = true;
            }
        }
        (result != Ty::BOTTOM).then_some((result, optional))
    }

    fn object_property(&self, ty: Ty, property: &str) -> Option<(Ty, bool)> {
        let TyKind::Object { props, index } = self.types.kind(ty) else {
            return None;
        };
        self.types
            .named_field(props, 0, property)
            .map(|(_, p)| (p.ty, p.optional))
            .or_else(|| index.map(|ty| (ty, true)))
    }

    pub(crate) fn index_signature(&mut self, ty: Ty) -> Option<Ty> {
        let shape = self.structure(ty)?;
        let TyKind::Object { index, .. } = self.types.kind(shape) else {
            return None;
        };
        index
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
