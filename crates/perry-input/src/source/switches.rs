//! The functions of a `switch`, which exist in all of its cases once it is entered.
use perry_parser::swc_ecma_ast as ast;
use swc_ecma_visit::{VisitMut, VisitMutWith};

/// The resolver learns the names of a case only when it reaches the case.
pub(super) struct DeclareAhead;
impl VisitMut for DeclareAhead {
    fn visit_mut_switch_stmt(&mut self, switch: &mut ast::SwitchStmt) {
        switch.visit_mut_children_with(self);
        let Some((first, later)) = switch.cases.split_first_mut() else {
            return;
        };
        let functions = later
            .iter()
            .flat_map(|case| super::blocks::declarations(&case.cons))
            .filter_map(ast::Decl::as_fn_decl);
        let signatures = functions.map(|declaration| {
            let function = ast::Function {
                span: declaration.function.span,
                ..Default::default()
            };
            ast::Stmt::Decl(ast::Decl::Fn(ast::FnDecl {
                ident: declaration.ident.clone(),
                declare: false,
                function: function.into(),
            }))
        });
        first.cons.splice(0..0, signatures);
    }
}

pub(crate) fn take_functions(switch: &mut ast::SwitchStmt) -> Vec<ast::Stmt> {
    let is_function =
        |statement: &mut ast::Stmt| statement.as_decl().is_some_and(ast::Decl::is_fn_decl);
    let mut functions = Vec::new();
    for case in &mut switch.cases {
        functions.extend(case.cons.extract_if(.., is_function));
    }
    functions
}
