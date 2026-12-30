//! Resolve a static local module graph before capability and WIT binding.

use crate::{
    hir_compat::Locations,
    source::{parse, pattern_bindings},
    source_files::normalize,
};
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::{
    Diagnostic, Result, bail_diag, bail_unsupported, codes, diag, ensure_unsupported, internal,
    unsupported,
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    path::{Path, PathBuf},
    rc::Rc,
};
use swc_common::{GLOBALS, Globals, Mark, SyntaxContext, util::take::Take};
use swc_ecma_transforms_base::{hygiene::hygiene, resolver};
use swc_ecma_visit::{Visit, VisitMut, VisitMutWith, VisitWith};

mod globals;
pub(crate) use globals::static_name;

use globals::{GlobalRefs, WEB_GLOBALS, free_globals, install_global_this_stmt};

type Exports = BTreeMap<String, ast::Ident>;

pub(crate) struct Loaded<'s> {
    pub(crate) module: ast::Module,
    pub(crate) exports: Exports,
    pub(crate) locations: Locations<'s>,
}

pub(crate) fn load<'s>(
    source: &'s str,
    file: &str,
    sources: &'s BTreeMap<String, String>,
    foreign: &HashMap<String, crate::wit::Foreign>,
) -> Result<Loaded<'s>> {
    let initial = parse(source, file)?;
    GLOBALS.set(&Globals::new(), || {
        let mut graph = Graph {
            foreign,
            type_imports: HashMap::new(),
            sources,
            loaded: BTreeMap::new(),
            pending: BTreeMap::new(),
            active: BTreeSet::new(),
            body: Vec::new(),
            next: 0,
            locations: Locations::default(),
            entry_path: normalize(Path::new(file)),
            entry_source: source,
            global_this_web: BTreeSet::new(),
        };
        // The entry module is the first source file, so a diagnostic without a span points at
        // it; the runtime module loads after the program but runs first.
        let path = normalize(Path::new(file));
        let exports = graph.module(&path, initial)?;
        let runtime = Path::new(RUNTIME.0);
        graph.require(runtime)?;
        graph.evaluate(runtime);
        graph.evaluate(&path);
        graph.reject_unevaluated_class_types()?;
        let mut module = ast::Module {
            body: graph.body,
            ..Default::default()
        };
        module.visit_mut_with(&mut hygiene());
        module.visit_mut_with(&mut ClearContexts);
        Ok(Loaded {
            module,
            locations: graph.locations,
            exports,
        })
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ImportedType<'r> {
    Foreign(crate::wit::Foreign<'r>),
    Integer(wit_parser::Type),
}

fn is_sdk_world_path(source: &str) -> bool {
    matches!(
        Path::new(source).file_name().and_then(|name| name.to_str()),
        Some("world" | "world.js" | "world.d.ts")
    )
}

/// Resolve SDK imports through the selected world even for in-memory source files.
fn wit_imports(module: &mut ast::Module, parent: &Path, sources: &BTreeMap<String, String>) {
    for item in &mut module.body {
        let ast::ModuleItem::ModuleDecl(decl) = item else {
            continue;
        };
        let source = match decl {
            ast::ModuleDecl::Import(import)
                if import.type_only
                    || !import.specifiers.is_empty()
                        && import
                            .specifiers
                            .iter()
                            .all(ast::ImportSpecifier::is_type_only) =>
            {
                &mut import.src
            }
            ast::ModuleDecl::ExportNamed(export)
                if export.type_only
                    || !export.specifiers.is_empty() && export.specifiers.iter().all(
                        |s| matches!(s, ast::ExportSpecifier::Named(named) if named.is_type_only),
                    ) =>
            {
                let Some(src) = &mut export.src else { continue };
                src
            }
            _ => continue,
        };
        let name = source.value.to_string_lossy();
        if local(&name) && is_sdk_world_path(&name) && resolve(parent, &name, sources).is_err() {
            source.value = "perry:wit-types".into();
        }
    }
}

fn local(name: &str) -> bool {
    name.starts_with("./") || name.starts_with("../")
}

/// Node built-in modules implemented in TypeScript and compiled like source modules.
const BUILTINS: [(&str, &str); 5] = [
    ("node:buffer", include_str!("node/buffer.ts")),
    ("node:events", include_str!("node/events.ts")),
    ("node:path", include_str!("node/path.ts")),
    ("node:querystring", include_str!("node/querystring.ts")),
    (
        "node:string_decoder",
        include_str!("node/string_decoder.ts"),
    ),
];

/// Operations that call guest functions, such as getters, `toJSON` and `valueOf` methods,
/// implemented in TypeScript. Every program runs this module first; the compiler calls its
/// functions where a dynamic value needs them ([crate::engine::solve::Runtime]).
pub(crate) static RUNTIME: (&str, std::sync::LazyLock<String>) = (
    "perry:runtime",
    std::sync::LazyLock::new(|| {
        [
            perry_mir::Intrinsic::DECLARATIONS,
            concat!(
                include_str!("runtime.ts"),
                include_str!("builtins.ts"),
                crate::engine::boundary::binary_bindings!(),
                include_str!("builtins/typed_array.ts"),
                include_str!("builtins/array.ts"),
                include_str!("builtins/collections.ts"),
                include_str!("builtins/iterator.ts"),
                include_str!("builtins/regex.ts"),
                include_str!("builtins/host.ts"),
                include_str!("builtins/reflect.ts")
            ),
        ]
        .concat()
    }),
);

/// The text of a module that the compiler provides.
pub(crate) fn embedded(path: &Path) -> Option<&'static str> {
    if path == Path::new(RUNTIME.0) {
        return Some(&RUNTIME.1);
    }
    BUILTINS
        .iter()
        .chain([&WEB_GLOBALS])
        .find(|(specifier, _)| path == Path::new(specifier))
        .map(|(_, text)| *text)
}

/// The source name of a binding in the flattened runtime module.
pub(crate) fn runtime_member(name: &str) -> Option<&str> {
    name.strip_prefix(crate::source::MODULE_PREFIX)?
        .strip_prefix("0_")
}

/// The `node:` specifier of a built-in module, imported with or without the scheme.
fn builtin(name: &str) -> Option<&'static str> {
    BUILTINS
        .iter()
        .map(|(specifier, _)| *specifier)
        .find(|specifier| *specifier == name || specifier.strip_prefix("node:") == Some(name))
}

/// Relative paths, built-in modules and the embedded modules they import join the flattened
/// module graph.
fn in_graph(name: &str) -> bool {
    local(name) || builtin(name).is_some() || name == WEB_GLOBALS.0 || name == RUNTIME.0
}

pub(crate) fn candidates(parent: &Path, name: &str) -> Result<Vec<PathBuf>> {
    ensure_unsupported!(local(name), "Re-exports require a local TypeScript module");
    let path = normalize(&parent.parent().unwrap_or(Path::new("")).join(name));
    let mut candidates = vec![path.clone()];
    if path.extension().is_none() {
        candidates.extend([
            path.with_extension("ts"),
            path.with_extension("d.ts"),
            path.join("index.ts"),
        ]);
    }
    if path.extension().is_some_and(|extension| extension == "js") {
        candidates.extend([path.with_extension("ts"), path.with_extension("d.ts")]);
    }
    Ok(candidates)
}

fn resolve(parent: &Path, name: &str, sources: &BTreeMap<String, String>) -> Result<PathBuf> {
    if let Some(specifier) = builtin(name) {
        return Ok(PathBuf::from(specifier));
    }
    if name == WEB_GLOBALS.0 || name == RUNTIME.0 {
        if name == WEB_GLOBALS.0
            && BUILTINS
                .iter()
                .any(|(specifier, _)| parent == Path::new(specifier))
        {
            return Ok(PathBuf::from(name));
        }
        bail_diag!(
            codes::UNRESOLVED_MODULE,
            "Cannot resolve '{name}' from {}",
            parent.display()
        );
    }
    candidates(parent, name)?
        .into_iter()
        .find(|path| sources.contains_key(path.to_string_lossy().as_ref()))
        .ok_or_else(|| {
            Diagnostic::new(
                codes::UNRESOLVED_MODULE,
                format!("Cannot resolve '{name}' from {}", parent.display()),
            )
        })
}

pub(crate) fn imports(module: &ast::Module) -> impl Iterator<Item = String> + '_ {
    module
        .body
        .iter()
        .filter_map(|item| match item {
            ast::ModuleItem::ModuleDecl(ast::ModuleDecl::Import(import)) => Some(&import.src),
            ast::ModuleItem::ModuleDecl(ast::ModuleDecl::ExportNamed(export)) => {
                export.src.as_ref()
            }
            ast::ModuleItem::ModuleDecl(ast::ModuleDecl::ExportAll(export)) => Some(&export.src),
            _ => None,
        })
        .map(|source| source.value.to_string_lossy().into_owned())
        .filter(|name| local(name))
}

/// Whether an import or re-export runs the module it names. As in Node, `import type` and
/// `export type` do not; neither does one binding only types of a built-in module, whose
/// initialization has no observable effect.
fn evaluates(declaration: &ast::ModuleDecl) -> bool {
    let (type_only, source, binds_only_types) = match declaration {
        ast::ModuleDecl::Import(import) => (
            import.type_only,
            &import.src,
            import.specifiers.iter().all(|specifier| {
                matches!(specifier, ast::ImportSpecifier::Named(named) if named.is_type_only)
            }),
        ),
        ast::ModuleDecl::ExportNamed(ast::NamedExport {
            type_only,
            src: Some(source),
            specifiers,
            ..
        }) => (
            *type_only,
            source,
            specifiers.iter().all(|specifier| {
                matches!(specifier, ast::ExportSpecifier::Named(named) if named.is_type_only)
            }),
        ),
        ast::ModuleDecl::ExportAll(export) => (export.type_only, &export.src, false),
        _ => return false,
    };
    !type_only && !(binds_only_types && builtin(&source.value.to_string_lossy()).is_some())
}

/// Interfaces and type aliases, which a module provides without being evaluated.
fn type_declaration(item: &ast::ModuleItem) -> bool {
    declared_type(item).is_some()
}

/// The name an interface or type alias declares.
fn declared_type(item: &ast::ModuleItem) -> Option<&ast::Ident> {
    let (ast::ModuleItem::ModuleDecl(ast::ModuleDecl::ExportDecl(ast::ExportDecl {
        decl, ..
    }))
    | ast::ModuleItem::Stmt(ast::Stmt::Decl(decl))) = item
    else {
        return None;
    };
    match decl {
        ast::Decl::TsInterface(interface) => Some(&interface.id),
        ast::Decl::TsTypeAlias(alias) => Some(&alias.id),
        _ => None,
    }
}

/// The runtime part of a loaded module: the modules its imports evaluate and its own statements.
struct Evaluation {
    dependencies: Vec<PathBuf>,
    items: Vec<ast::ModuleItem>,
}

struct Graph<'a, 'f> {
    sources: &'a BTreeMap<String, String>,
    foreign: &'f HashMap<String, crate::wit::Foreign<'f>>,
    type_imports: HashMap<ImportedType<'f>, ast::Ident>,
    loaded: BTreeMap<PathBuf, Rc<Exports>>,
    /// Loaded modules that no evaluating import has reached yet.
    pending: BTreeMap<PathBuf, Evaluation>,
    active: BTreeSet<PathBuf>,
    body: Vec<ast::ModuleItem>,
    /// The index of the last loaded module other than the runtime module.
    next: usize,
    locations: Locations<'a>,
    entry_path: PathBuf,
    entry_source: &'a str,
    global_this_web: BTreeSet<&'static str>,
}
impl<'a> Graph<'a, '_> {
    /// The text of a resolved module: the entry, a built-in or an acquired source file.
    fn text(&self, path: &Path) -> Result<&'a str> {
        if path == self.entry_path {
            return Ok(self.entry_source);
        }
        embedded(path)
            .or_else(|| {
                self.sources
                    .get(path.to_string_lossy().as_ref())
                    .map(String::as_str)
            })
            .ok_or_else(|| internal!("Missing module source: {}", path.display()))
    }
    fn dependency(
        &mut self,
        parent: &Path,
        source: &ast::Str,
        declaration: &ast::ModuleDecl,
        evaluated: &mut Vec<PathBuf>,
    ) -> Result<Rc<Exports>> {
        let path = resolve(parent, &source.value.to_string_lossy(), self.sources)
            .map_err(|error| self.locations.annotate(error, source.span))?;
        if !self.loaded.contains_key(&path) && self.active.contains(&path) {
            return Err(self.locations.annotate(
                diag!(
                    codes::CYCLIC_IMPORT,
                    "Cyclic local module imports are unsupported: {}",
                    path.display()
                ),
                source.span,
            ));
        }
        let exports = self.require(&path)?;
        if evaluates(declaration) {
            evaluated.push(path);
        }
        Ok(exports)
    }
    /// Load the module at `path` once and return its bindings.
    fn require(&mut self, path: &Path) -> Result<Rc<Exports>> {
        if let Some(exports) = self.loaded.get(path) {
            return Ok(Rc::clone(exports));
        }
        let module = parse(self.text(path)?, &path.to_string_lossy())?;
        let exports = Rc::new(self.module(path, module)?);
        self.loaded.insert(path.to_owned(), Rc::clone(&exports));
        Ok(exports)
    }
    /// Append the statements of a module after those of the modules it evaluates, once.
    fn evaluate(&mut self, path: &Path) {
        let Some(evaluation) = self.pending.remove(path) else {
            return;
        };
        for dependency in &evaluation.dependencies {
            self.evaluate(dependency);
        }
        self.body.extend(evaluation.items);
        if path == Path::new(WEB_GLOBALS.0)
            && !self.global_this_web.is_empty()
            && let Some(exports) = self.loaded.get(path)
        {
            for &name in &self.global_this_web {
                if let Some(binding) = exports.get(name) {
                    self.body.push(install_global_this_stmt(name, binding));
                }
            }
        }
    }
    /// Reject a type naming a class of a module that no evaluating import reaches: Perry types
    /// an instance by its class's runtime declaration. Types count from the statements, through
    /// the type declarations they name, since TypeScript erases an unused declaration.
    fn reject_unevaluated_class_types(&self) -> Result<()> {
        let classes: HashSet<ast::Id> = self
            .pending
            .values()
            .flat_map(|evaluation| &evaluation.items)
            .filter_map(|item| match item {
                ast::ModuleItem::Stmt(ast::Stmt::Decl(ast::Decl::Class(class))) => {
                    Some(class.ident.to_id())
                }
                _ => None,
            })
            .collect();
        if classes.is_empty() {
            return Ok(());
        }
        let mut declarations: HashMap<ast::Id, Vec<&ast::ModuleItem>> = HashMap::new();
        for item in &self.body {
            if let Some(name) = declared_type(item) {
                declarations.entry(name.to_id()).or_default().push(item);
            }
        }
        struct ClassTypes<'c> {
            classes: &'c HashSet<ast::Id>,
            declarations: &'c HashMap<ast::Id, Vec<&'c ast::ModuleItem>>,
            reached: HashSet<ast::Id>,
            pending: Vec<&'c ast::ModuleItem>,
            first: Option<ast::Ident>,
        }
        impl ClassTypes<'_> {
            fn name(&mut self, id: &ast::Ident) {
                let key = id.to_id();
                if self.classes.contains(&key) {
                    self.first.get_or_insert_with(|| id.clone());
                } else if let Some(items) = self.declarations.get(&key)
                    && self.reached.insert(key)
                {
                    self.pending.extend(items);
                }
            }
        }
        impl Visit for ClassTypes<'_> {
            fn visit_ts_entity_name(&mut self, name: &ast::TsEntityName) {
                match name {
                    ast::TsEntityName::Ident(id) => self.name(id),
                    _ => name.visit_children_with(self),
                }
            }
            fn visit_ts_expr_with_type_args(&mut self, node: &ast::TsExprWithTypeArgs) {
                if let ast::Expr::Ident(id) = &*node.expr {
                    self.name(id);
                }
                node.visit_children_with(self);
            }
        }
        let mut types = ClassTypes {
            classes: &classes,
            declarations: &declarations,
            reached: HashSet::new(),
            pending: Vec::new(),
            first: None,
        };
        self.body
            .iter()
            .filter(|item| declared_type(item).is_none())
            .for_each(|item| item.visit_with(&mut types));
        while let Some(item) = types.pending.pop() {
            item.visit_with(&mut types);
        }
        match types.first {
            Some(class) => Err(self.locations.annotate(
                unsupported!(
                    "Class '{}' is used as a type, but its module is only imported with `import type` and never evaluated; import the class as a value",
                    crate::hir_compat::display_name(&class.sym)
                ),
                class.span,
            )),
            None => Ok(()),
        }
    }
    fn module(&mut self, path: &Path, mut module: ast::Module) -> Result<Exports> {
        wit_imports(&mut module, path, self.sources);
        // Each parser invocation owns a source map; give merged bindings disjoint spans.
        struct Rebase(u32);
        impl VisitMut for Rebase {
            fn visit_mut_span(&mut self, span: &mut swc_common::Span) {
                if !span.is_dummy() {
                    span.lo.0 += self.0;
                    span.hi.0 += self.0;
                }
            }
        }
        let offset = self.locations.add(path.to_owned(), self.text(path)?)?;
        module.visit_mut_with(&mut Rebase(offset));
        crate::source::validate_ast(&module, &self.locations)?;
        self.active.insert(path.to_owned());
        if path.to_string_lossy().ends_with(".d.ts") {
            module.body.retain(type_declaration);
        }
        // The runtime module is module 0, so its functions have fixed names ([runtime_function]).
        let index = if path == Path::new(RUNTIME.0) {
            0
        } else {
            self.next += 1;
            self.next
        };
        let unresolved = Mark::new();
        resolve_module_scopes(&mut module, unresolved);
        // The embedded modules that implement globals use the native ones.
        let globals = if [RUNTIME.0, WEB_GLOBALS.0].map(Path::new).contains(&path) {
            GlobalRefs::default()
        } else {
            free_globals(&module, SyntaxContext::empty().apply_mark(unresolved))
        };
        let mut evaluated = Vec::new();
        let global_exports = if globals.free.is_empty() && globals.on_global_this.is_empty() {
            None
        } else {
            let path = PathBuf::from(WEB_GLOBALS.0);
            let exports = self.require(&path)?;
            evaluated.push(path);
            Some(exports)
        };
        let (mut renamer, exports) = self.bind_module(&module, path, index, &mut evaluated)?;
        let mut items = Vec::new();
        if let Some(exports) = global_exports {
            for id in globals.free {
                let binding = exports
                    .get(id.0.as_ref())
                    .ok_or_else(|| internal!("the globals module does not export {}", id.0))?;
                renamer.names.insert(id, binding.clone());
            }
            for name in globals.on_global_this {
                self.global_this_web.insert(name);
            }
        }
        for mut item in module.body {
            if declared_type(&item).is_some_and(|id| renamer.replaced.contains(&id.span)) {
                continue;
            }
            if let ast::ModuleItem::ModuleDecl(ast::ModuleDecl::Import(import)) = &mut item
                && !import.specifiers.is_empty()
            {
                import
                    .specifiers
                    .retain(|spec| !renamer.replaced.contains(&spec.local().span));
                if import.specifiers.is_empty() {
                    continue;
                }
            }
            let mut item = match item {
                ast::ModuleItem::ModuleDecl(ast::ModuleDecl::Import(import))
                    if in_graph(&import.src.value.to_string_lossy()) =>
                {
                    continue;
                }
                ast::ModuleItem::ModuleDecl(
                    ast::ModuleDecl::ExportNamed(_) | ast::ModuleDecl::ExportAll(_),
                ) => continue,
                ast::ModuleItem::ModuleDecl(ast::ModuleDecl::ExportDecl(export)) => {
                    ast::ModuleItem::Stmt(ast::Stmt::Decl(export.decl))
                }
                ast::ModuleItem::ModuleDecl(ast::ModuleDecl::ExportDefaultExpr(export)) => {
                    ast::ModuleItem::Stmt(ast::Stmt::Decl(ast::Decl::Var(Box::new(ast::VarDecl {
                        span: export.span,
                        kind: ast::VarDeclKind::Const,
                        decls: vec![ast::VarDeclarator {
                            span: export.span,
                            name: default_binding(index, export.span).into(),
                            init: Some(export.expr),
                            definite: false,
                        }],
                        ..Default::default()
                    }))))
                }
                item => item,
            };
            item.visit_mut_with(&mut renamer);
            if type_declaration(&item) {
                self.body.push(item);
            } else {
                items.push(item);
            }
        }
        if let Some((error, span)) = renamer.error {
            return Err(self.locations.annotate(error, span));
        }
        self.pending.insert(
            path.to_owned(),
            Evaluation {
                dependencies: evaluated,
                items,
            },
        );
        self.active.remove(path);
        Ok(exports)
    }

    fn bind_module(
        &mut self,
        module: &ast::Module,
        path: &Path,
        index: usize,
        evaluated: &mut Vec<PathBuf>,
    ) -> Result<(Rename, Exports)> {
        let entry = path == self.entry_path;
        let mut named_exports = Vec::new();
        let mut names = HashMap::new();
        let mut types = HashMap::new();
        let mut replaced = HashSet::new();
        let mut namespaces = HashMap::new();
        let mut module_objects = HashMap::new();
        let mut exports = Exports::new();
        let sdk = (path.to_string_lossy().ends_with(".d.ts")
            && self
                .text(path)?
                .contains("Generated by Perry-WIT SDK compiler."))
        .then(|| ast::Str::from("perry:wit-types"));
        // The entry module keeps its names, which no generated name can equal; the bindings of
        // every other module take its module prefix.
        let module_binding = |id: &ast::Ident| {
            if entry {
                return id.clone();
            }
            ast::Ident::new(
                crate::source::module_binding_name(index, &id.sym).into(),
                id.span,
                id.ctxt,
            )
        };
        for item in &module.body {
            let local = match item {
                ast::ModuleItem::ModuleDecl(ast::ModuleDecl::ExportDecl(export)) => {
                    Some((&export.decl, true))
                }
                ast::ModuleItem::Stmt(ast::Stmt::Decl(decl)) => Some((decl, false)),
                _ => None,
            };
            if let Some((decl, exported)) = local {
                for id in declared(decl)? {
                    if crate::source::is_reserved_binding(&id.sym) {
                        return Err(self
                            .locations
                            .annotate(unsupported!("Reserved compiler name in source"), id.span));
                    }
                    // A supplied SDK may describe a wider world. Declarations outside the
                    // selected world remain ordinary TypeScript types.
                    let binding = if exported
                        && let Some(src) = &sdk
                        && let Some(binding) = self.type_binding(src, &id.sym, id.span)?
                    {
                        replaced.insert(id.span);
                        binding
                    } else {
                        module_binding(id)
                    };
                    if exported {
                        insert_export(&mut exports, id.sym.to_string(), binding.clone())?;
                    }
                    names.insert(id.to_id(), binding);
                }
                continue;
            }
            let ast::ModuleItem::ModuleDecl(declaration) = item else {
                continue;
            };
            match declaration {
                ast::ModuleDecl::Import(import) => {
                    let source = import.src.value.to_string_lossy();
                    let dependency = in_graph(&source)
                        .then(|| self.dependency(path, &import.src, declaration, evaluated))
                        .transpose()?;
                    for specifier in &import.specifiers {
                        let local = specifier.local();
                        let imported;
                        let name: &str = match (specifier, &dependency) {
                            (ast::ImportSpecifier::Named(named), _) => {
                                imported = named.imported.as_ref().map(ast::ModuleExportName::atom);
                                imported.as_deref().unwrap_or(&local.sym)
                            }
                            (ast::ImportSpecifier::Default(_), Some(_)) => "default",
                            (ast::ImportSpecifier::Namespace(_), Some(exports)) => {
                                namespaces.insert(
                                    local.to_id(),
                                    Namespace {
                                        specifier: source.clone().into_owned(),
                                        exports: Rc::clone(exports),
                                    },
                                );
                                continue;
                            }
                            (_, None) => {
                                names.insert(local.to_id(), module_binding(local));
                                continue;
                            }
                        };
                        let target = if let Some(exports) = &dependency {
                            let module = Namespace {
                                specifier: source.clone().into_owned(),
                                exports: Rc::clone(exports),
                            };
                            let target = (module.export(name))
                                .map_err(|error| self.locations.annotate(error, local.span))?
                                .clone();
                            let aliases =
                                exports.values().filter(|export| export.sym == target.sym);
                            if name == "default"
                                && builtin(&source).is_some()
                                && aliases.count() == 1
                            {
                                module_objects.insert(local.to_id(), module);
                            }
                            target
                        } else if let Some(target) =
                            self.type_binding(&import.src, name, local.span)?
                        {
                            replaced.insert(local.span);
                            target
                        } else if import.src.value == "perry:wit-types" {
                            return Err(self.locations.annotate(
                                diag!(
                                    codes::UNKNOWN_EXPORT,
                                    "The generated SDK has no type '{name}'"
                                ),
                                local.span,
                            ));
                        } else {
                            names.insert(local.to_id(), module_binding(local));
                            continue;
                        };
                        let bindings = if import.type_only || specifier.is_type_only() {
                            &mut types
                        } else {
                            &mut names
                        };
                        bindings.insert(local.to_id(), target);
                    }
                }
                ast::ModuleDecl::ExportNamed(export) => {
                    if let Some(src) = export.src.as_ref()
                        && !in_graph(&src.value.to_string_lossy())
                    {
                        for specifier in &export.specifiers {
                            let ast::ExportSpecifier::Named(named) = specifier else {
                                bail_unsupported!("Only named type re-exports are supported");
                            };
                            let name = named.orig.atom();
                            let binding =
                                self.type_binding(src, &name, named.span)?.ok_or_else(|| {
                                    self.locations.annotate(
                                        diag!(
                                            codes::UNKNOWN_EXPORT,
                                            "Unknown type export '{name}'"
                                        ),
                                        named.span,
                                    )
                                })?;
                            let exported = named.exported.as_ref().unwrap_or(&named.orig).atom();
                            insert_export(&mut exports, exported.to_string(), binding)?;
                        }
                        continue;
                    }
                    let dependency = export
                        .src
                        .as_deref()
                        .map(|source| self.dependency(path, source, declaration, evaluated))
                        .transpose()?;
                    named_exports.push((export, dependency));
                }
                ast::ModuleDecl::ExportAll(export) => {
                    for (name, binding) in self
                        .dependency(path, &export.src, declaration, evaluated)?
                        .iter()
                    {
                        if name != "default" {
                            insert_export(&mut exports, name.clone(), binding.clone())?;
                        }
                    }
                }
                ast::ModuleDecl::ExportDefaultExpr(export) if !entry => {
                    insert_export(
                        &mut exports,
                        "default".to_owned(),
                        default_binding(index, export.span),
                    )?;
                }
                ast::ModuleDecl::ExportDefaultDecl(_) if !entry => {
                    bail_unsupported!("A module's default export must be an expression")
                }
                ast::ModuleDecl::ExportDefaultDecl(_) | ast::ModuleDecl::ExportDefaultExpr(_) => {
                    bail_unsupported!(
                        "Component modules use named function exports, not default exports"
                    )
                }
                _ => {}
            }
        }
        // A named local export can precede the import or declaration that binds it.
        for (export, dependency) in named_exports {
            for specifier in &export.specifiers {
                let ast::ExportSpecifier::Named(named) = specifier else {
                    bail_unsupported!("Only named local re-exports are supported");
                };
                let original = named.orig.atom();
                let original_str: &str = original.as_ref();
                let binding = if let Some(dependency) = &dependency {
                    dependency.get(original_str)
                } else if let ast::ModuleExportName::Ident(id) = &named.orig {
                    let id = id.to_id();
                    if export.type_only || named.is_type_only {
                        types.get(&id).or_else(|| names.get(&id))
                    } else {
                        names.get(&id).or_else(|| types.get(&id))
                    }
                } else {
                    None
                }
                .ok_or_else(|| diag!(codes::UNKNOWN_EXPORT, "Unknown export '{original_str}'"))?;
                let exported = named
                    .exported
                    .as_ref()
                    .map_or_else(|| original.to_string(), |name| name.atom().to_string());
                insert_export(&mut exports, exported, binding.clone())?;
            }
        }
        Ok((
            Rename {
                replaced,
                types,
                names,
                namespaces,
                module_objects,
                error: None,
            },
            exports,
        ))
    }

    /// One HIR binding per foreign declaration, independent of module evaluation.
    fn type_binding(
        &mut self,
        src: &ast::Str,
        name: &str,
        span: swc_common::Span,
    ) -> Result<Option<ast::Ident>> {
        let source = src.value.to_string_lossy();
        if !crate::shapes::imports::is_foreign_source(&source) {
            return Ok(None);
        }
        let module = source.strip_prefix("wit:").unwrap_or(&source);
        let key = if module == "perry:types" {
            let Some(&(_, ty, _)) = perry_contract::types::INTEGERS
                .iter()
                .find(|(n, _, _)| *n == name)
            else {
                return Ok(None);
            };
            ImportedType::Integer(ty)
        } else {
            match self.foreign.get(&format!("{module}#{name}")) {
                Some(&foreign) => ImportedType::Foreign(foreign),
                None if module == "perry:wit-types"
                    && matches!(name, "WitInput" | "WitResource") =>
                {
                    return Ok(Some(ast::Ident::new_no_ctxt(name.into(), span)));
                }
                None => return Ok(None),
            }
        };
        let binding = self.type_imports.entry(key).or_insert_with(|| {
            let resource = matches!(key,
                ImportedType::Foreign(crate::wit::Foreign::Type(ty)) if ty.resource().is_some()
            );
            self.next += 1;
            let local = ast::Ident::new(
                crate::source::module_binding_name(self.next, name).into(),
                span,
                SyntaxContext::empty().apply_mark(Mark::new()),
            );
            self.body
                .push(ast::ModuleItem::ModuleDecl(ast::ModuleDecl::Import(
                    ast::ImportDecl {
                        span,
                        src: Box::new(src.clone()),
                        type_only: !resource,
                        with: None,
                        phase: ast::ImportPhase::Evaluation,
                        specifiers: vec![ast::ImportSpecifier::Named(ast::ImportNamedSpecifier {
                            span,
                            local: local.clone(),
                            imported: Some(ast::ModuleExportName::Ident(ast::Ident::new_no_ctxt(
                                name.into(),
                                span,
                            ))),
                            is_type_only: false,
                        })],
                    },
                )));
            local
        });
        Ok(Some(binding.clone()))
    }
}

fn insert_export(exports: &mut Exports, name: String, binding: ast::Ident) -> Result<()> {
    use std::collections::btree_map::Entry;
    match exports.entry(name) {
        Entry::Vacant(entry) => {
            entry.insert(binding);
            Ok(())
        }
        Entry::Occupied(entry) => {
            bail_diag!(
                codes::AMBIGUOUS_EXPORT,
                "Ambiguous export '{}'",
                entry.key()
            )
        }
    }
}
fn declared(decl: &ast::Decl) -> Result<Vec<&ast::Ident>> {
    Ok(match decl {
        ast::Decl::Fn(function) => vec![&function.ident],
        ast::Decl::Class(class) => vec![&class.ident],
        ast::Decl::TsInterface(interface) => vec![&interface.id],
        ast::Decl::TsTypeAlias(alias) => vec![&alias.id],
        ast::Decl::Var(var) => {
            let mut names = Vec::new();
            for declaration in &var.decls {
                pattern_bindings(&declaration.name, &mut |id, _| names.push(id));
            }
            names
        }
        _ => bail_unsupported!(
            "Static modules support functions, type declarations, and constant bindings"
        ),
    })
}
/// The binding of `export default <expr>` in the module numbered `index`.
fn default_binding(index: usize, span: swc_common::Span) -> ast::Ident {
    ast::Ident::new(
        crate::source::module_binding_name(index, "default").into(),
        span,
        SyntaxContext::empty(),
    )
}

/// A namespace import of a graph module, read by static member.
struct Namespace {
    specifier: String,
    exports: Rc<Exports>,
}

impl Namespace {
    fn export(&self, name: &str) -> Result<&ast::Ident> {
        self.exports.get(name).ok_or_else(|| {
            diag!(
                codes::UNKNOWN_EXPORT,
                "Module '{}' has no export '{name}'",
                self.specifier
            )
        })
    }
}

struct Rename {
    // A type declaration can share its SWC identifier with an unrelated runtime import.
    replaced: HashSet<swc_common::Span>,
    types: HashMap<ast::Id, ast::Ident>,
    names: HashMap<ast::Id, ast::Ident>,
    namespaces: HashMap<ast::Id, Namespace>,
    module_objects: HashMap<ast::Id, Namespace>,
    error: Option<(Diagnostic, swc_common::Span)>,
}
impl Rename {
    fn type_name(&mut self, id: &mut ast::Ident) {
        if let Some(binding) = self.types.get(&id.to_id()) {
            id.sym = binding.sym.clone();
            id.ctxt = binding.ctxt;
        } else {
            id.visit_mut_with(self);
        }
    }

    /// Resolve a static read from a namespace import.
    fn member_binding(&mut self, member: &ast::MemberExpr) -> Option<ast::Ident> {
        let ast::Expr::Ident(object) = member.obj.as_ref() else {
            return None;
        };
        let id = object.to_id();
        let name = globals::static_name(&member.prop);
        let error = if let Some(namespace) = self.namespaces.get(&id) {
            match name {
                Some(name) => match namespace.export(name) {
                    Ok(binding) => return Some(binding.clone()),
                    Err(error) => error,
                },
                None => unsupported!("Local namespaces require a declared static member"),
            }
        } else {
            self.module_objects.get(&id)?.export(name?).err()?
        };
        self.error.get_or_insert((error, member.span));
        None
    }

    /// The operand of `delete` or of an update, which writes a member instead of reading it: a
    /// `Reflect` member stays the native one, whose frozen property throws, and a namespace
    /// member is rejected.
    fn visit_written(&mut self, operand: &mut ast::Expr) {
        let ast::Expr::Member(member) = operand else {
            return operand.visit_mut_with(self);
        };
        if let ast::Expr::Ident(object) = member.obj.as_ref()
            && let Some(namespace) = self.namespaces.get(&object.to_id())
        {
            let error = unsupported!(
                "The members of module namespace '{}' are read-only",
                namespace.specifier
            );
            self.error.get_or_insert((error, member.span));
            return;
        }
        member.visit_mut_children_with(self);
    }
}
impl VisitMut for Rename {
    fn visit_mut_ts_type_ref(&mut self, reference: &mut ast::TsTypeRef) {
        if let ast::TsEntityName::Ident(id) = &mut reference.type_name {
            self.type_name(id);
            reference.type_params.visit_mut_with(self);
        } else {
            reference.visit_mut_children_with(self);
        }
    }

    fn visit_mut_ts_expr_with_type_args(&mut self, base: &mut ast::TsExprWithTypeArgs) {
        if let ast::Expr::Ident(id) = base.expr.as_mut() {
            self.type_name(id);
            base.type_args.visit_mut_with(self);
        } else {
            base.visit_mut_children_with(self);
        }
    }

    fn visit_mut_import_named_specifier(&mut self, import: &mut ast::ImportNamedSpecifier) {
        import
            .imported
            .get_or_insert_with(|| ast::ModuleExportName::Ident(import.local.clone()));
        import.local.visit_mut_with(self);
    }
    fn visit_mut_prop(&mut self, property: &mut ast::Prop) {
        if let ast::Prop::Shorthand(id) = property {
            let key = ast::PropName::Ident(ast::IdentName::new(id.sym.clone(), id.span));
            let mut value = id.clone();
            value.visit_mut_with(self);
            *property = ast::Prop::KeyValue(ast::KeyValueProp {
                key,
                value: Box::new(ast::Expr::Ident(value)),
            });
        } else {
            property.visit_mut_children_with(self);
        }
    }
    fn visit_mut_object_pat_prop(&mut self, prop: &mut ast::ObjectPatProp) {
        if let ast::ObjectPatProp::Assign(assign) = prop
            && self.names.contains_key(&assign.key.to_id())
        {
            let binding = assign.key.take();
            let key = ast::IdentName::new(binding.id.sym.clone(), binding.id.span);
            let value = match assign.value.take() {
                Some(default) => ast::Pat::Assign(ast::AssignPat {
                    span: assign.span,
                    left: Box::new(binding.into()),
                    right: default,
                }),
                None => binding.into(),
            };
            *prop = ast::KeyValuePatProp {
                key: key.into(),
                value: Box::new(value),
            }
            .into();
        }
        prop.visit_mut_children_with(self);
    }
    fn visit_mut_expr(&mut self, expression: &mut ast::Expr) {
        if let ast::Expr::Member(member) = expression
            && let Some(binding) = self.member_binding(member)
        {
            *expression = ast::Expr::Ident(ast::Ident::new(binding.sym, member.span, binding.ctxt));
            return;
        }
        expression.visit_mut_children_with(self);
    }
    fn visit_mut_unary_expr(&mut self, unary: &mut ast::UnaryExpr) {
        if unary.op == ast::UnaryOp::Delete {
            self.visit_written(&mut unary.arg);
        } else {
            unary.visit_mut_children_with(self);
        }
    }
    fn visit_mut_update_expr(&mut self, update: &mut ast::UpdateExpr) {
        self.visit_written(&mut update.arg);
    }
    fn visit_mut_ident(&mut self, id: &mut ast::Ident) {
        if let Some(name) = self.names.get(&id.to_id()) {
            id.sym = name.sym.clone();
            id.ctxt = name.ctxt;
        } else if let Some(namespace) = self.namespaces.get(&id.to_id()) {
            self.error.get_or_insert_with(|| {
                (
                    unsupported!(
                        "Module '{}' is imported as a namespace here, which may only be used for static member access",
                        namespace.specifier
                    ),
                    id.span,
                )
            });
        }
    }
}
/// SWC hoists every unmarked import into the value namespace. Pre-marking type-only
/// bindings leaves its TypeScript resolver in charge of their type references alone.
fn resolve_module_scopes(module: &mut ast::Module, unresolved: Mark) {
    let scope = Mark::new();
    let ctxt = SyntaxContext::empty().apply_mark(scope);
    for item in &mut module.body {
        if let ast::ModuleItem::ModuleDecl(ast::ModuleDecl::Import(import)) = item {
            for specifier in &mut import.specifiers {
                if import.type_only || specifier.is_type_only() {
                    specifier.local_mut().ctxt = ctxt;
                }
            }
        }
    }
    module.visit_mut_with(&mut resolver(unresolved, scope, true));
}

struct ClearContexts;
impl VisitMut for ClearContexts {
    fn visit_mut_syntax_context(&mut self, context: &mut SyntaxContext) {
        *context = SyntaxContext::empty();
    }
}
