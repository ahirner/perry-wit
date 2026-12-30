//! Source validation, lexical binding facts and expression locations from SWC.
use crate::engine::types::{InitialValue, LocalFlags};
use crate::hir_compat::Locations;
pub(crate) mod constructors;
pub(crate) use constructors::{CollectionKind, Constructor};
mod blocks;
mod early_errors;
mod names;
mod parser;
mod program;
mod scopes;
pub(crate) mod scripts;
mod statics;
mod switches;
pub(crate) use names::{FreshNames, MODULE_PREFIX, is_reserved_binding, module_binding_name};
pub(crate) use parser::parse;
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::{Diagnostic, Result, codes, unsupported};
pub(crate) use program::{
    ArgumentMode, Arguments, Bodies, Callee, CallerKind, InstanceBodies, InstanceClass,
    InstanceFunction, ModuleDeclarations, SourceCall, SourceModule,
};
pub(crate) use statics::{Adoption, CombinatorInput, Settlement, StaticMethod};
use std::collections::{HashMap, HashSet};
use swc_common::{Span, Spanned};
use swc_ecma_visit::{Visit, VisitMut, VisitMutWith, VisitWith};
pub(crate) use switches::take_functions;

pub(crate) use crate::engine::types::ClassId;

pub(crate) use perry_hir::ir::ClassComputedMemberKind as MemberKind;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(crate) enum ClassHome {
    Prototype,
    Constructor,
}

#[derive(Clone, Copy)]
pub(crate) struct NamedMember<'s> {
    pub(crate) name: &'s str,
    pub(crate) kind: MemberKind,
    pub(crate) home: ClassHome,
}

impl NamedMember<'_> {
    pub(crate) fn private(self) -> bool {
        self.name.starts_with('#')
    }
}

pub(crate) fn has_parent(class: &perry_hir::ir::Class) -> bool {
    class.extends.is_some() || class.extends_name.is_some() || class.extends_expr.is_some()
}

impl ClassId {
    pub(crate) fn of(class: &perry_hir::ir::Class) -> Option<Self> {
        (!crate::hir_compat::is_object_literal(&class.name)).then_some(Self(class.id))
    }
}

/// Lexical facts about one binding name or pattern, keyed by its start offset.
/// The scanner records a site only when it learns a fact there. A declaration without a record,
/// such as an unannotated parameter, a `catch` binding or a nested function name, has no facts.
#[derive(Clone, Copy, Default)]
struct SourceBinding {
    initial: InitialValue,
    iteration: Option<crate::hir_compat::Binding>,
    inferred_end: Option<u32>,
    flags: LocalFlags,
}

pub(crate) fn validate_ast(module: &ast::Module, locations: &Locations<'_>) -> Result<()> {
    #[derive(Default)]
    struct SyntaxValidator {
        invalid_surrogate: Option<Span>,
        from_async: Option<Span>,
        enum_decl: Option<Span>,
    }

    impl Visit for SyntaxValidator {
        fn visit_ts_enum_decl(&mut self, decl: &ast::TsEnumDecl) {
            if !decl.declare {
                self.enum_decl.get_or_insert(decl.span);
            }
        }
        fn visit_str(&mut self, string: &ast::Str) {
            if string.value.as_str().is_none() {
                self.invalid_surrogate.get_or_insert(string.span);
            }
        }
        fn visit_tpl_element(&mut self, text: &ast::TplElement) {
            if text.cooked.as_ref().is_some_and(|v| v.as_str().is_none()) {
                self.invalid_surrogate.get_or_insert(text.span);
            }
        }
        // `perry-hir` reads `Array.fromAsync` as a global binding `fromAsync`.
        fn visit_member_expr(&mut self, member: &ast::MemberExpr) {
            if matches!(member.obj.as_ref(), ast::Expr::Ident(id) if id.sym == "Array")
                && matches!(&member.prop, ast::MemberProp::Ident(id) if id.sym == "fromAsync")
            {
                self.from_async.get_or_insert(member.span);
            }
            member.visit_children_with(self);
        }
    }

    let mut v = SyntaxValidator::default();
    module.visit_with(&mut v);
    for (hit, msg) in [
        (
            v.invalid_surrogate,
            "lone UTF-16 surrogate in a string literal; Perry strings contain Unicode scalars only",
        ),
        (v.from_async, "Array.fromAsync is not supported"),
        (
            v.enum_decl,
            "TypeScript enum declarations are not supported yet; use a union of string or number literals instead",
        ),
    ] {
        if let Some(span) = hit {
            return Err(locations.annotate(unsupported!("{msg}"), span));
        }
    }
    Ok(())
}

#[derive(Default)]
pub(crate) struct Analysis {
    pub(crate) using_sites: HashSet<u32>,
    bindings: HashMap<u32, SourceBinding>,
    pub(crate) classes: HashSet<ast::Id>,
    pub(crate) sparse_arrays: bool,
    function_names: FunctionNames,
    /// The start offsets of the methods, getters and setters of object literals, which are no
    /// constructors.
    methods: HashSet<u32>,

    pub(crate) names: FreshNames,
}

impl Analysis {
    fn binding(&mut self, span: Span) -> &mut SourceBinding {
        self.bindings.entry(span.lo.0).or_default()
    }

    pub(crate) fn record_iteration(&mut self, span: Span, binding: crate::hir_compat::Binding) {
        self.binding(span).iteration = Some(binding);
    }

    /// A binding at `span` that the compiler declares without a type annotation.
    pub(crate) fn record_inferred(&mut self, span: Span) {
        self.binding(span).inferred_end = Some(span.hi.0);
    }

    /// The `name` of the function declaration or of the anonymous function, arrow or class
    /// expression starting at `lo`, which Perry displays under the name of an enclosing binding.
    pub(crate) fn function_name(&self, lo: u32) -> Option<&FunctionName> {
        self.function_names.get(&lo)
    }

    /// Records that `value`, if an anonymous function, arrow or class expression, takes `name`
    /// (NamedEvaluation); it has none elsewhere.
    fn name_function(&mut self, value: &ast::Expr, name: impl Into<FunctionName>) {
        if let Some(lo) = anonymous_function(value) {
            self.function_names.insert(lo, name.into());
        }
    }
}

/// The `name` of functions and anonymous classes, by start offset.
pub(crate) type FunctionNames = HashMap<u32, FunctionName>;

/// The names that functions are declared with, which hygiene replaces where one shadows another.
pub(crate) fn declared_names(module: &ast::Module) -> FunctionNames {
    struct Declarations(FunctionNames);
    impl Visit for Declarations {
        fn visit_fn_decl(&mut self, declaration: &ast::FnDecl) {
            let name = crate::hir_compat::strip_module_prefix(&declaration.ident.sym);
            self.0.insert(declaration.function.span.lo.0, name.into());
            declaration.visit_children_with(self);
        }
    }
    let mut declarations = Declarations(HashMap::new());
    module.visit_with(&mut declarations);
    declarations.0
}

/// The `name` an anonymous function, arrow or class expression takes from where it stands.
pub(crate) enum FunctionName {
    /// It stands where nothing names it, so its `name` is empty.
    Unnamed,
    /// A binding, an assignment to a name, a property or field key, a default or
    /// `export default` names it.
    Named(String),
    /// A computed key names it when the program runs.
    Computed,
}

/// A noncomputed identifier or string. In particular, `["__proto__"]` defines an ordinary property.
pub(crate) fn declared_key(key: &ast::PropName) -> Option<&str> {
    match key {
        ast::PropName::Ident(id) => Some(&id.sym),
        ast::PropName::Str(s) => s.value.as_str(),
        _ => None,
    }
}

impl From<&str> for FunctionName {
    fn from(name: &str) -> Self {
        Self::Named(name.to_owned())
    }
}

impl From<&ast::PropName> for FunctionName {
    fn from(key: &ast::PropName) -> Self {
        match key {
            ast::PropName::Num(key) if key.value.fract() == 0.0 && key.value.abs() < 1e21 => {
                Self::Named(format!("{}", key.value as i128))
            }
            _ => declared_key(key).map_or(Self::Computed, Self::from),
        }
    }
}

pub(crate) struct Operand<'a> {
    pub(crate) expr: &'a ast::Expr,
    pub(crate) asserted_non_null: bool,
}

pub(crate) fn operand(expr: &ast::Expr) -> Operand<'_> {
    let mut asserted_non_null = false;
    let expr = expr.unwrap_with(|e| match e {
        ast::Expr::Paren(p) => Some(&p.expr),
        ast::Expr::TsAs(t) => Some(&t.expr),
        ast::Expr::TsNonNull(t) => {
            asserted_non_null = true;
            Some(&t.expr)
        }
        ast::Expr::TsSatisfies(t) => Some(&t.expr),
        ast::Expr::TsTypeAssertion(t) => Some(&t.expr),
        ast::Expr::TsConstAssertion(t) => Some(&t.expr),
        _ => None,
    });
    Operand {
        expr,
        asserted_non_null,
    }
}

fn anonymous_function(expr: &ast::Expr) -> Option<u32> {
    match operand(expr).expr {
        ast::Expr::Fn(function) if function.ident.is_none() => Some(function.function.span.lo.0),
        ast::Expr::Arrow(arrow) => Some(arrow.span.lo.0),
        ast::Expr::Class(class) if class.ident.is_none() => Some(class.class.span.lo.0),
        _ => None,
    }
}

pub(crate) fn analyze(
    module: &mut ast::Module,
    function_names: FunctionNames,
    locations: &mut Locations<'_>,
    top_level: swc_common::SyntaxContext,
    unresolved: swc_common::SyntaxContext,
) -> Result<Analysis> {
    #[derive(PartialEq, Eq, Clone, Copy)]
    enum Declaration {
        Lexical,
        Var,
        Parameter,
    }

    impl Declaration {
        fn for_variable(kind: ast::VarDeclKind) -> Self {
            if kind == ast::VarDeclKind::Var {
                Self::Var
            } else {
                Self::Lexical
            }
        }
    }

    #[derive(Copy, Clone)]
    enum PrivateSlot {
        Complete,
        Getter(bool),
        Setter(bool),
    }

    struct AstScanner<'a, 's> {
        locations: &'a mut Locations<'s>,
        top_level: swc_common::SyntaxContext,
        analysis: Analysis,
        unresolved: swc_common::SyntaxContext,
        declarations: HashMap<ast::Id, Declaration>,
        private: Vec<HashMap<swc_atoms::Atom, PrivateSlot>>,
        function_body: bool,
        error: Option<Diagnostic>,
    }

    impl AstScanner<'_, '_> {
        fn scoped(&mut self, function_body: bool, visit: impl FnOnce(&mut Self)) {
            let outer = std::mem::replace(&mut self.function_body, function_body);
            visit(self);
            self.function_body = outer;
        }

        fn syntax_error(&mut self, span: Span, message: String) {
            self.error.get_or_insert_with(|| {
                self.locations
                    .annotate(Diagnostic::new(codes::PARSE_ERROR, message), span)
            });
        }

        fn declare(&mut self, ident: &ast::Ident, kind: Declaration) {
            if let Some(previous) = self.declarations.insert(ident.to_id(), kind)
                && (previous == Declaration::Lexical || kind == Declaration::Lexical)
            {
                self.syntax_error(
                    ident.span,
                    format!("Identifier '{}' has already been declared", ident.sym),
                );
            }
        }

        fn record_pattern(&mut self, pat: &ast::Pat, kind: Declaration) {
            walk_pattern(pat, false, &mut |site, annotated| {
                let (span, name) = match site {
                    BindingSite::Name(name) => {
                        self.declare(name, kind);
                        (name.span, Some(name))
                    }
                    BindingSite::Pattern(span) => (span, None),
                };
                if kind == Declaration::Parameter {
                    if annotated {
                        self.analysis
                            .binding(span)
                            .flags
                            .insert(LocalFlags::PARAM_ANNOTATED);
                    }
                } else if let Some(name) = name {
                    let binding = self.analysis.binding(span);
                    if !annotated {
                        binding.inferred_end = Some(span.hi.0);
                    }
                    if name.ctxt == self.top_level {
                        binding.flags.insert(LocalFlags::MODULE);
                    }
                }
            });
        }
    }

    impl VisitMut for AstScanner<'_, '_> {
        fn visit_mut_function_body(&mut self, body: &mut ast::FunctionBody) {
            self.scoped(true, |this| body.visit_mut_children_with(this));
        }

        fn visit_mut_block_stmt(&mut self, block: &mut ast::BlockStmt) {
            self.scoped(false, |this| block.visit_mut_children_with(this));
        }

        fn visit_mut_switch_stmt(&mut self, stmt: &mut ast::SwitchStmt) {
            self.scoped(false, |this| stmt.visit_mut_children_with(this));
        }

        fn visit_mut_fn_decl(&mut self, decl: &mut ast::FnDecl) {
            if decl.function.body.is_some() && !decl.declare {
                self.declare(
                    &decl.ident,
                    if self.function_body {
                        Declaration::Var
                    } else {
                        Declaration::Lexical
                    },
                );
            }
            decl.visit_mut_children_with(self);
        }

        fn visit_mut_import_decl(&mut self, import: &mut ast::ImportDecl) {
            if !import.type_only {
                for spec in &import.specifiers {
                    self.declare(spec.local(), Declaration::Lexical);
                }
            }
            import.visit_mut_children_with(self);
        }

        fn visit_mut_using_decl(&mut self, decl: &mut ast::UsingDecl) {
            for item in &decl.decls {
                self.record_pattern(&item.name, Declaration::Lexical);
            }
            self.analysis.using_sites.insert(decl.span.lo.0);
            self.analysis
                .using_sites
                .extend(decl.decls.iter().map(|binding| binding.span.lo.0));
            decl.visit_mut_children_with(self);
        }

        fn visit_mut_class_members(&mut self, body: &mut Vec<ast::ClassMember>) {
            use PrivateSlot::*;
            use ast::{
                ClassMember::{AutoAccessor, PrivateMethod, PrivateProp},
                MethodKind,
            };
            // The body sees every declaration. Only outer names are visible in `extends`.
            let mut names = HashMap::new();
            for member in body.iter() {
                let (key, slot) = match member {
                    PrivateProp(f) => (&f.key, Complete),
                    PrivateMethod(m) => (
                        &m.key,
                        match m.kind {
                            MethodKind::Getter => Getter(m.is_static),
                            MethodKind::Setter => Setter(m.is_static),
                            MethodKind::Method => Complete,
                        },
                    ),
                    AutoAccessor(a) if let ast::Key::Private(key) = &a.key => (key, Complete),
                    _ => continue,
                };
                if let Some(previous) = names.insert(key.name.clone(), slot) {
                    match (previous, slot) {
                        (Getter(a), Setter(b)) | (Setter(a), Getter(b)) if a == b => {
                            names.insert(key.name.clone(), Complete);
                        }
                        _ => self.syntax_error(
                            key.span,
                            format!("Private name '#{}' has already been declared", key.name),
                        ),
                    }
                }
            }
            self.private.push(names);
            body.visit_mut_children_with(self);
            self.private.pop();
        }

        fn visit_mut_private_name(&mut self, key: &mut ast::PrivateName) {
            if !self
                .private
                .iter()
                .rev()
                .any(|scope| scope.contains_key(&key.name))
            {
                self.syntax_error(
                    key.span,
                    format!("Private name '#{}' is not declared", key.name),
                );
            }
        }

        fn visit_mut_unary_expr(&mut self, expr: &mut ast::UnaryExpr) {
            if expr.op == ast::UnaryOp::Delete {
                let member = match operand(&expr.arg).expr {
                    ast::Expr::Member(m) => Some(m),
                    ast::Expr::OptChain(chain) => chain.base.as_member(),
                    _ => None,
                };
                if let Some(ast::MemberProp::PrivateName(key)) = member.map(|m| &m.prop) {
                    self.syntax_error(
                        key.span,
                        format!("Cannot delete private name '#{}'", key.name),
                    );
                }
            }
            expr.visit_mut_children_with(self);
        }

        fn visit_mut_class_decl(&mut self, decl: &mut ast::ClassDecl) {
            if !decl.declare {
                self.declare(&decl.ident, Declaration::Lexical);
            }
            self.analysis.classes.insert(decl.ident.to_id());
            decl.visit_mut_children_with(self);
        }

        fn visit_mut_ident(&mut self, ident: &mut ast::Ident) {
            self.analysis.names.reserve(&ident.sym);
        }

        fn visit_mut_new_expr(&mut self, expr: &mut ast::NewExpr) {
            self.analysis.sparse_arrays |=
                expr.callee.as_ident().is_some_and(|id| id.sym == "Array")
                    && expr.args.as_ref().is_some_and(|args| args.len() == 1);
            expr.visit_mut_children_with(self);
        }

        fn visit_mut_array_lit(&mut self, array: &mut ast::ArrayLit) {
            self.analysis.sparse_arrays |= array.elems.iter().any(Option::is_none);
            array.visit_mut_children_with(self);
        }
        fn visit_mut_param(&mut self, param: &mut ast::Param) {
            self.record_pattern(&param.pat, Declaration::Parameter);
            param.visit_mut_children_with(self);
        }
        fn visit_mut_arrow_expr(&mut self, arrow: &mut ast::ArrowExpr) {
            for pat in &arrow.params {
                self.record_pattern(pat, Declaration::Parameter);
            }
            arrow.visit_mut_children_with(self);
        }
        fn visit_mut_for_head(&mut self, head: &mut ast::ForHead) {
            if let ast::ForHead::VarDecl(var) = head {
                for decl in &mut var.decls {
                    self.record_pattern(&decl.name, Declaration::for_variable(var.kind));
                    decl.visit_mut_children_with(self);
                }
            } else {
                head.visit_mut_children_with(self);
            }
        }
        fn visit_mut_var_decl(&mut self, declaration: &mut ast::VarDecl) {
            if declaration.declare {
                return declaration.visit_mut_children_with(self);
            }
            let kind = Declaration::for_variable(declaration.kind);
            declaration.decls.retain_mut(|decl| {
                // A repeated `var` without an initializer does not reset its binding.
                if kind == Declaration::Var
                    && decl.init.is_none()
                    && let ast::Pat::Ident(name) = &decl.name
                    && matches!(
                        self.declarations.get(&name.to_id()),
                        Some(Declaration::Var | Declaration::Parameter)
                    )
                {
                    return false;
                }
                if let ast::Pat::Ident(name) = &mut decl.name {
                    if let Some(annotation) = &mut name.type_ann
                        && let ast::TsType::TsKeywordType(written) = &mut *annotation.type_ann
                        && written.kind == ast::TsKeywordTypeKind::TsAnyKeyword
                    {
                        // Perry replaces `any` with the type of a `new` expression.
                        written.kind = ast::TsKeywordTypeKind::TsUnknownKeyword;
                    }
                    if let Some(init) = &decl.init {
                        self.analysis.name_function(init, name.sym.as_str());
                        if operand(init).asserted_non_null {
                            self.analysis
                                .binding(name.span)
                                .flags
                                .insert(LocalFlags::NON_NULL_ASSERTION);
                        }
                        if matches!(
                            init.unwrap_parens(),
                            ast::Expr::TsAs(_) | ast::Expr::TsTypeAssertion(_)
                        ) {
                            self.analysis
                                .binding(name.span)
                                .flags
                                .insert(LocalFlags::ASSERTED);
                        }
                    } else {
                        // HIR uses the same expression for a missing initializer and an explicit `= undefined`.
                        self.analysis.binding(name.span).initial = InitialValue::Undefined;
                    }
                }
                self.record_pattern(&decl.name, kind);
                decl.visit_mut_children_with(self);
                true
            });
        }
        fn visit_mut_update_expr(&mut self, update: &mut ast::UpdateExpr) {
            strip_target_assertions(&mut update.arg);
            update.visit_mut_children_with(self);
        }
        fn visit_mut_simple_assign_target(&mut self, target: &mut ast::SimpleAssignTarget) {
            if let ast::SimpleAssignTarget::Paren(group) = target {
                strip_target_assertions(&mut group.expr);
            }
            target.visit_mut_children_with(self);
        }
        fn visit_mut_assign_expr(&mut self, assign: &mut ast::AssignExpr) {
            use ast::AssignOp::{AndAssign, Assign, NullishAssign, OrAssign};
            if matches!(assign.op, Assign | AndAssign | OrAssign | NullishAssign)
                && let ast::AssignTarget::Simple(ast::SimpleAssignTarget::Ident(name)) =
                    &assign.left
            {
                self.analysis
                    .name_function(&assign.right, name.sym.as_str());
            }
            assign.visit_mut_children_with(self);
        }
        fn visit_mut_key_value_prop(&mut self, prop: &mut ast::KeyValueProp) {
            if declared_key(&prop.key) != Some("__proto__") {
                self.analysis.name_function(&prop.value, &prop.key);
            }
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_method_prop(&mut self, prop: &mut ast::MethodProp) {
            self.analysis.methods.insert(prop.function.span.lo.0);
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_getter_prop(&mut self, prop: &mut ast::GetterProp) {
            self.analysis.methods.insert(prop.span.lo.0);
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_setter_prop(&mut self, prop: &mut ast::SetterProp) {
            self.analysis.methods.insert(prop.span.lo.0);
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_class_member(&mut self, member: &mut ast::ClassMember) {
            let inferred = match member {
                ast::ClassMember::ClassProp(prop) if let Some(value) = &prop.value => {
                    self.analysis.name_function(value, &prop.key);
                    prop.type_ann.is_none()
                }
                ast::ClassMember::PrivateProp(prop) if let Some(value) = &prop.value => {
                    self.analysis
                        .name_function(value, FunctionName::Named(format!("#{}", prop.key.name)));
                    prop.type_ann.is_none()
                }
                _ => false,
            };
            if inferred {
                self.analysis.record_inferred(member.span());
            }
            member.visit_mut_children_with(self);
        }
        fn visit_mut_assign_pat(&mut self, pattern: &mut ast::AssignPat) {
            if let ast::Pat::Ident(name) = pattern.left.as_ref() {
                self.analysis
                    .name_function(&pattern.right, name.sym.as_str());
            }
            pattern.visit_mut_children_with(self);
        }
        fn visit_mut_assign_pat_prop(&mut self, prop: &mut ast::AssignPatProp) {
            if let Some(value) = &prop.value {
                self.analysis.name_function(value, prop.key.sym.as_str());
            }
            prop.visit_mut_children_with(self);
        }
        fn visit_mut_export_default_expr(&mut self, export: &mut ast::ExportDefaultExpr) {
            self.analysis.name_function(&export.expr, "default");
            export.visit_mut_children_with(self);
        }
        fn visit_mut_expr(&mut self, expr: &mut ast::Expr) {
            if matches!(
                expr,
                ast::Expr::Fn(_) | ast::Expr::Arrow(_) | ast::Expr::Class(_)
            ) && let Some(lo) = anonymous_function(expr)
            {
                (self.analysis.function_names)
                    .entry(lo)
                    .or_insert(FunctionName::Unnamed);
            }
            expr.visit_mut_children_with(self);
            if let Err(error) = constructors::bind(expr, self.unresolved, self.locations) {
                self.error.get_or_insert(error);
            }
            self.locations.bind_expression(expr);
        }
    }

    fn strip_target_assertions(expr: &mut ast::Expr) {
        use swc_common::util::take::Take;
        loop {
            let inner = match expr {
                ast::Expr::Paren(p) => &mut p.expr,
                ast::Expr::TsAs(a) => &mut a.expr,
                ast::Expr::TsTypeAssertion(a) => &mut a.expr,
                ast::Expr::TsNonNull(a) => &mut a.expr,
                ast::Expr::TsSatisfies(a) => &mut a.expr,
                _ => return,
            };
            *expr = *inner.take();
        }
    }

    let mut scanner = AstScanner {
        locations,
        top_level,
        analysis: Analysis {
            function_names,
            ..Analysis::default()
        },
        unresolved,
        declarations: HashMap::new(),
        private: Vec::new(),
        function_body: false,
        error: None,
    };
    module.visit_mut_with(&mut scanner);
    scanner.error.map_or(Ok(scanner.analysis), Err)
}

enum BindingSite<'a> {
    Name(&'a ast::BindingIdent),
    Pattern(Span),
}

pub(crate) fn pattern_bindings<'a>(
    pat: &'a ast::Pat,
    visit: &mut impl FnMut(&'a ast::Ident, bool),
) {
    walk_pattern(pat, false, &mut |site, annotated| {
        if let BindingSite::Name(id) = site {
            visit(id, annotated);
        }
    });
}

fn walk_pattern<'a>(
    pat: &'a ast::Pat,
    inherited: bool,
    visit: &mut impl FnMut(BindingSite<'a>, bool),
) {
    match pat {
        ast::Pat::Ident(binding) => visit(
            BindingSite::Name(binding),
            inherited || binding.type_ann.is_some(),
        ),
        ast::Pat::Array(array) => {
            let annotated = inherited || array.type_ann.is_some();
            visit(BindingSite::Pattern(array.span), annotated);
            for element in array.elems.iter().flatten() {
                walk_pattern(element, annotated, visit);
            }
        }
        ast::Pat::Object(object) => {
            let annotated = inherited || object.type_ann.is_some();
            visit(BindingSite::Pattern(object.span), annotated);
            for prop in &object.props {
                match prop {
                    ast::ObjectPatProp::KeyValue(kv) => walk_pattern(&kv.value, annotated, visit),
                    ast::ObjectPatProp::Assign(assign) => {
                        visit(BindingSite::Name(&assign.key), annotated)
                    }
                    ast::ObjectPatProp::Rest(rest) => walk_pattern(&rest.arg, annotated, visit),
                }
            }
        }
        ast::Pat::Rest(rest) => {
            let annotated = inherited || rest.type_ann.is_some();
            visit(BindingSite::Pattern(rest.span), annotated);
            walk_pattern(&rest.arg, annotated, visit);
        }
        ast::Pat::Assign(assign) => walk_pattern(&assign.left, inherited, visit),
        ast::Pat::Invalid(_) | ast::Pat::Expr(_) => {}
    }
}
