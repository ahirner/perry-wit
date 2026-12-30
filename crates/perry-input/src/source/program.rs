use super::{Binding, ClassId, LocalFlags, Locations};
use perry_contract::types::{INTEGERS, Integer};
use perry_hir::{ir::ImportSpecifier, types::Type};
use perry_hir::{
    ir::{Class, Function, Import, Interface, Module, Stmt, TypeAlias},
    types::{FuncId, LocalId},
};
use std::collections::HashMap;

pub(crate) struct ModuleDeclarations {
    pub(crate) using_sites: std::collections::HashSet<u32>,
    pub(crate) name: String,
    pub(crate) imports: Vec<Import>,
    pub(crate) interfaces: Vec<Interface>,
    pub(crate) type_aliases: Vec<TypeAlias>,
    /// Indexed by `FuncId`. Anonymous closures have no name, and neither does one that no
    /// binding, property or default names, whose display name Perry takes from an enclosing
    /// binding.
    closure_names: Vec<Option<String>>,
    /// The start offsets of the methods, getters and setters of object literals, where Perry's
    /// closures of them start.
    method_offsets: std::collections::HashSet<u32>,
    /// Indexed by `ClassId`. Anonymous class expressions have an empty name, as one that no
    /// binding, property or default names does.
    class_names: Vec<Option<String>>,
}

impl ModuleDeclarations {
    pub(crate) fn closure_name(&self, id: FuncId) -> &str {
        self.closure_names
            .get(id as usize)
            .and_then(Option::as_deref)
            .unwrap_or_default()
    }

    /// Whether the closure at `offset` is a method, getter or setter of an object literal.
    pub(crate) fn is_method_at(&self, offset: u32) -> bool {
        self.method_offsets.contains(&offset)
    }

    pub(crate) fn class_name(&self, id: u32) -> Option<&str> {
        self.class_names.get(id as usize)?.as_deref()
    }
}

/// Column of `T` indexed by a dense Perry HIR id.
fn dense<T>(entries: impl IntoIterator<Item = (u32, T)>) -> Vec<Option<T>> {
    let mut entries: Vec<_> = entries.into_iter().collect();
    entries.sort_unstable_by_key(|&(id, _)| id);
    let mut column = Vec::new();
    for (id, value) in entries {
        column.resize_with(id as usize, || None);
        column.push(Some(value));
    }
    column
}

pub struct LocalDeclaration {
    pub(crate) initial: super::InitialValue,
    pub kind: Option<Binding>,
    pub(crate) span: swc_common::Span,
    pub(crate) flags: LocalFlags,
}

pub struct SourceModule<'s> {
    pub(crate) member_prefix: String,
    pub(crate) locations: Locations<'s>,
    pub resources: std::collections::BTreeMap<crate::wit::ResourceId, ClassId>,
    pub(crate) sparse_arrays: bool,
    pub(crate) declarations: ModuleDeclarations,
    pub bodies: Bodies,
}

impl<'s> SourceModule<'s> {
    pub(crate) fn bind(
        mut module: Module,
        mut analysis: super::Analysis,
        locations: Locations<'s>,
        resources: std::collections::BTreeMap<crate::wit::ResourceId, ClassId>,
        dispose_aliases: Vec<LocalId>,
    ) -> Self {
        for class in &mut module.classes {
            // Only an annotation fixes the field's storage. The solver already evaluates initializers.
            for field in class.fields.iter_mut().chain(&mut class.static_fields) {
                if analysis
                    .bindings
                    .get(&field.byte_offset)
                    .is_some_and(|b| b.inferred_end.is_some())
                {
                    field.ty = perry_hir::types::Type::Any;
                }
            }
            for field in &mut class.fields {
                if field.is_private
                    && field.key_expr.is_none()
                    && !matches!(field.origin, perry_hir::ir::ClassFieldOrigin::Capture)
                    && field.name.starts_with('#')
                {
                    let name = &field.name;
                    field.name = perry_hir::private_names::private_value_key(class.id, name);
                }
            }
        }
        let locals = dense(module.local_source_spans.into_iter().map(|(id, span)| {
            let span = swc_common::Span::new(
                swc_common::BytePos(span.start),
                swc_common::BytePos(span.end),
            );
            let mut binding = analysis
                .bindings
                .get(&span.lo.0)
                .copied()
                .unwrap_or_default();
            if binding.inferred_end == Some(span.hi.0) {
                binding.flags.insert(LocalFlags::INFERRED);
            }
            (
                id,
                LocalDeclaration {
                    span,
                    flags: binding.flags,
                    initial: binding.initial,
                    kind: binding.kind,
                },
            )
        }));
        // A function takes its `name` from where it stands (NamedEvaluation), not from the
        // enclosing binding Perry displays: the one at `lo` has none for `Some(None)`, and keeps
        // Perry's for `None`.
        let named = |lo: Option<u32>| match lo.and_then(|lo| analysis.function_name(lo))? {
            super::FunctionName::Named(name) => Some(Some(name.clone())),
            super::FunctionName::Unnamed => Some(None),
            super::FunctionName::Computed => None,
        };
        let mut closure_names = std::mem::take(&mut module.closure_display_names);
        for (&id, text) in &module.closure_source_text {
            match named(text.source_span.map(|(lo, _)| lo)) {
                Some(Some(name)) => closure_names.insert(id, name),
                Some(None) => closure_names.remove(&id),
                None => None,
            };
        }
        let mut class_names = std::mem::take(&mut module.class_display_names);
        for (&id, text) in &module.class_source_text {
            let start = u32::try_from(text.source_range().start).ok();
            if let Some(name) = named(start.map(|start| start + 1)) {
                class_names.insert(id, name.unwrap_or_default());
            }
        }
        Self {
            locations,
            resources,
            member_prefix: analysis.names.prefix("member"),
            sparse_arrays: analysis.sparse_arrays,
            declarations: ModuleDeclarations {
                using_sites: analysis.using_sites,
                name: module.name,
                imports: module.imports,
                interfaces: module.interfaces,
                type_aliases: module.type_aliases,
                closure_names: dense(closure_names),
                method_offsets: analysis.methods,
                class_names: dense(class_names),
            },
            bodies: Bodies {
                integers: HashMap::new(),
                locals,
                dispose_aliases,
                has_top_level_await: module.has_top_level_await,
                init: module.init,
                functions: module.functions,
                classes: module.classes,
            },
        }
    }
}

pub struct Bodies {
    integers: HashMap<String, Integer>,
    /// Indexed by `LocalId`. Perry records source spans for authored declarations only.
    pub(crate) locals: Vec<Option<LocalDeclaration>>,
    pub(crate) dispose_aliases: Vec<LocalId>,
    pub has_top_level_await: bool,
    pub init: Vec<Stmt>,
    pub functions: Vec<Function>,
    pub classes: Vec<Class>,
}

impl SourceModule<'_> {
    pub fn functions<'a>(
        &'a self,
        world: &'a crate::wit::WorldTypes,
    ) -> impl Iterator<Item = (&'a str, crate::wit::ImportedFunction<'a>)> {
        self.declarations.imports.iter().flat_map(move |import| {
            let path = import.source.strip_prefix("wit:").unwrap_or(&import.source);
            import.specifiers.iter().filter_map(move |item| {
                let ImportSpecifier::Named { local, imported } = item else {
                    return None;
                };
                Some((
                    local.as_str(),
                    world.callable(&format!("{path}#{imported}"))?,
                ))
            })
        })
    }

    pub(crate) fn resolve_integers(&mut self, world: &crate::wit::WorldTypes) {
        use crate::wit::Foreign;
        let widths = &mut self.bodies.integers;
        for import in &self.declarations.imports {
            let path = import.source.strip_prefix("wit:").unwrap_or(&import.source);
            for item in &import.specifiers {
                let ImportSpecifier::Named { local, imported } = item else {
                    continue;
                };
                let width = if path == "perry:types" {
                    INTEGERS
                        .iter()
                        .find(|(name, _, _)| *name == imported)
                        .map(|&(_, _, i)| i)
                } else if !world.foreign().is_empty()
                    && let Some(Foreign::Type(ty)) =
                        world.foreign().get(&format!("{path}#{imported}"))
                {
                    ty.integer()
                } else {
                    None
                };
                if let Some(i) = width {
                    widths.insert(local.clone(), i);
                }
            }
        }
        if widths.is_empty() {
            return;
        }
        let mut aliases: HashMap<&str, Vec<&str>> = HashMap::new();
        for alias in &self.declarations.type_aliases {
            if let Type::Named(name) = &alias.ty {
                aliases.entry(name).or_default().push(&alias.name);
            }
        }
        let mut next = Vec::new();
        for (root, children) in &aliases {
            if let Some(&i) = widths.get(*root) {
                next.extend(children.iter().map(|name| (*name, i)));
            }
        }
        while let Some((name, i)) = next.pop() {
            if widths.insert(name.to_owned(), i).is_none()
                && let Some(children) = aliases.remove(name)
            {
                next.extend(children.into_iter().map(|child| (child, i)));
            }
        }
    }
}

impl Bodies {
    pub fn source_expressions<'a>(&'a self, mut visit: impl FnMut(&'a perry_hir::ir::Expr)) {
        use perry_hir::tdz_check::{
            for_each_class_expr, for_each_function_expr, for_each_stmts_expr,
        };
        for_each_stmts_expr(&self.init, &mut visit);
        for f in &self.functions {
            if crate::source::runtime_member(&f.name).is_none() {
                for_each_function_expr(f, &mut visit);
            }
        }
        for c in &self.classes {
            for_each_class_expr(c, &mut visit);
        }
    }
    pub fn script(&self, name: &str) -> Option<FuncId> {
        self.functions
            .iter()
            .find(|f| crate::source::runtime_member(&f.name) == Some(name))
            .map(|f| f.id)
    }

    pub fn integer(&self, t: &Type) -> Option<Integer> {
        match t {
            Type::Named(n) => self.integers.get(n).copied(),
            _ => None,
        }
    }

    pub fn declarations(&self) -> &[Option<LocalDeclaration>] {
        &self.locals
    }
}
