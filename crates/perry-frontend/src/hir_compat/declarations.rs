//! The early error of a binding that a scope declares twice (ECMA-262 16.2.1.1, 14.2.1.1).
use super::Locations;
use perry_parser::swc_ecma_ast as ast;
use perry_wit_diagnostics::{Diagnostic, Result, codes};
use std::collections::HashMap;
use swc_ecma_visit::{Visit, VisitWith};

/// Fails on the second declaration of a binding unless both declare it as `var` does: `var`
/// itself, a parameter, or a function at the top level of a function body. The resolver gives
/// the declarations of one binding one identity. Overload signatures and ambient declarations
/// declare nothing.
pub(super) fn check(module: &ast::Module, locations: &Locations<'_>) -> Result<()> {
    let mut declarations = Declarations::default();
    module.visit_with(&mut declarations);
    match declarations.duplicate {
        Some(ident) => Err(locations.annotate(
            Diagnostic::new(
                codes::PARSE_ERROR,
                format!("Identifier '{}' has already been declared", ident.sym),
            ),
            ident.span,
        )),
        None => Ok(()),
    }
}

#[derive(Default)]
struct Declarations {
    /// Whether each binding has a lexical declaration.
    lexical: HashMap<ast::Id, bool>,
    /// Whether the statements visited are the top level of a function body.
    function_body: bool,
    duplicate: Option<ast::Ident>,
}

impl Declarations {
    fn declare(&mut self, ident: &ast::Ident, lexical: bool) {
        if let Some(previous) = self.lexical.insert(ident.to_id(), lexical)
            && (previous || lexical)
        {
            self.duplicate.get_or_insert_with(|| ident.clone());
        }
    }

    fn pattern(&mut self, pat: &ast::Pat, lexical: bool) {
        for name in swc_ecma_utils::find_pat_ids::<_, ast::Ident>(pat) {
            self.declare(&name, lexical);
        }
    }

    fn scoped(&mut self, function_body: bool, visit: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.function_body, function_body);
        visit(self);
        self.function_body = outer;
    }
}

impl Visit for Declarations {
    fn visit_function_body(&mut self, body: &ast::FunctionBody) {
        self.scoped(true, |this| body.visit_children_with(this));
    }

    fn visit_block_stmt(&mut self, block: &ast::BlockStmt) {
        self.scoped(false, |this| block.visit_children_with(this));
    }

    fn visit_switch_stmt(&mut self, stmt: &ast::SwitchStmt) {
        self.scoped(false, |this| stmt.visit_children_with(this));
    }

    fn visit_param(&mut self, param: &ast::Param) {
        self.pattern(&param.pat, false);
        param.visit_children_with(self);
    }

    fn visit_arrow_expr(&mut self, arrow: &ast::ArrowExpr) {
        for param in &arrow.params {
            self.pattern(param, false);
        }
        arrow.visit_children_with(self);
    }

    fn visit_fn_decl(&mut self, decl: &ast::FnDecl) {
        if decl.function.body.is_some() && !decl.declare {
            self.declare(&decl.ident, !self.function_body);
        }
        decl.function.visit_with(self);
    }

    fn visit_class_decl(&mut self, decl: &ast::ClassDecl) {
        if !decl.declare {
            self.declare(&decl.ident, true);
        }
        decl.class.visit_with(self);
    }

    fn visit_var_decl(&mut self, decl: &ast::VarDecl) {
        if !decl.declare {
            for declarator in &decl.decls {
                self.pattern(&declarator.name, decl.kind != ast::VarDeclKind::Var);
            }
        }
        decl.visit_children_with(self);
    }

    fn visit_using_decl(&mut self, decl: &ast::UsingDecl) {
        for declarator in &decl.decls {
            self.pattern(&declarator.name, true);
        }
        decl.visit_children_with(self);
    }

    fn visit_import_decl(&mut self, import: &ast::ImportDecl) {
        if !import.type_only {
            for spec in &import.specifiers {
                self.declare(spec.local(), true);
            }
        }
    }

    /// Namespaces merge with the functions, classes and enums of their name.
    fn visit_ts_module_decl(&mut self, _: &ast::TsModuleDecl) {}
}
