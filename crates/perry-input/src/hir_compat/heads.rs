//! The variables that the head of a `for` loop declares.
use super::{
    iterations::{Captured, Step, iteration},
    streams::{block, when},
};
use perry_parser::swc_ecma_ast as ast;
use std::collections::HashSet;
use swc_common::{DUMMY_SP, util::take::Take};
use swc_ecma_utils::ExprFactory;
use swc_ecma_visit::{Visit, VisitMut, VisitMutWith, VisitWith};

#[derive(Default)]
struct Uses {
    head: Vec<ast::Ident>,
    captured: HashSet<ast::Id>,
    in_function: bool,
    destructures: bool,
}

impl Uses {
    fn enter<T: VisitWith<Self>>(&mut self, function: &T) {
        let outer = std::mem::replace(&mut self.in_function, true);
        function.visit_children_with(self);
        self.in_function = outer;
    }

    fn declares(&self, id: &ast::Ident) -> bool {
        self.head.iter().any(|head| head.to_id() == id.to_id())
    }

    fn of_loop(
        declaration: &ast::VarDecl,
        loop_: &ast::ForStmt,
        generator: bool,
    ) -> (&'static [Step], Vec<ast::Ident>) {
        let mut uses = Self::default();
        for declarator in &declaration.decls {
            crate::source::pattern_bindings(&declarator.name, &mut |id, _| {
                uses.head.push(id.clone());
            });
        }
        loop_.update.visit_with(&mut uses);
        let statement_update = generator && uses.destructures;
        declaration.visit_with(&mut uses);
        loop_.test.visit_with(&mut uses);
        let in_head = !uses.captured.is_empty();
        loop_.body.visit_with(&mut uses);
        let captured = if uses.captured.is_empty() {
            Captured::Never
        } else if in_head {
            Captured::Anywhere
        } else {
            Captured::BodyOnly
        };
        let mut variables = uses.head;
        variables.retain(|variable| uses.captured.contains(&variable.to_id()));
        (iteration(captured, statement_update), variables)
    }
}

impl Visit for Uses {
    fn visit_assign_target_pat(&mut self, node: &ast::AssignTargetPat) {
        self.destructures |= !self.in_function;
        node.visit_children_with(self);
    }
    fn visit_function(&mut self, node: &ast::Function) {
        self.enter(node);
    }
    fn visit_arrow_expr(&mut self, node: &ast::ArrowExpr) {
        self.enter(node);
    }
    fn visit_class(&mut self, node: &ast::Class) {
        self.enter(node);
    }
    fn visit_getter_prop(&mut self, node: &ast::GetterProp) {
        self.enter(node);
    }
    fn visit_setter_prop(&mut self, node: &ast::SetterProp) {
        self.enter(node);
    }
    fn visit_ident(&mut self, id: &ast::Ident) {
        if self.in_function && self.declares(id) {
            self.captured.insert(id.to_id());
        }
    }
}

/// Turns each `continue` of a loop into a `break` out of its body.
struct Continues<'a> {
    labels: &'a [(swc_common::Span, ast::Ident)],
    body: ast::Ident,
    nested: bool,
}

impl Continues<'_> {
    fn enter<T: VisitMutWith<Self>>(&mut self, inner: &mut T) {
        let outer = std::mem::replace(&mut self.nested, true);
        inner.visit_mut_children_with(self);
        self.nested = outer;
    }
}

impl VisitMut for Continues<'_> {
    fn visit_mut_function(&mut self, _: &mut ast::Function) {}
    fn visit_mut_arrow_expr(&mut self, _: &mut ast::ArrowExpr) {}
    fn visit_mut_class(&mut self, _: &mut ast::Class) {}
    fn visit_mut_for_stmt(&mut self, node: &mut ast::ForStmt) {
        self.enter(node);
    }
    fn visit_mut_for_of_stmt(&mut self, node: &mut ast::ForOfStmt) {
        self.enter(node);
    }
    fn visit_mut_for_in_stmt(&mut self, node: &mut ast::ForInStmt) {
        self.enter(node);
    }
    fn visit_mut_while_stmt(&mut self, node: &mut ast::WhileStmt) {
        self.enter(node);
    }
    fn visit_mut_do_while_stmt(&mut self, node: &mut ast::DoWhileStmt) {
        self.enter(node);
    }
    fn visit_mut_stmt(&mut self, statement: &mut ast::Stmt) {
        if let ast::Stmt::Continue(jump) = statement
            && jump.label.as_ref().map_or(!self.nested, |label| {
                self.labels.iter().any(|(_, own)| own.sym == label.sym)
            })
        {
            *statement = ast::BreakStmt {
                span: jump.span,
                label: Some(self.body.clone()),
            }
            .into();
        } else {
            statement.visit_mut_children_with(self);
        }
    }
}

fn declare(name: ast::Ident, value: ast::Ident) -> ast::Stmt {
    value
        .into_var_decl(ast::VarDeclKind::Let, name.into())
        .into()
}

fn assign(target: ast::Ident, value: ast::Ident) -> ast::Stmt {
    value
        .make_assign_to(ast::AssignOp::Assign, target.into())
        .into_stmt()
}

impl super::Prepare<'_> {
    /// Gives each iteration its own copy of the variables that a function captures
    /// (CreatePerIterationEnvironment, ECMAScript 14.7.4.4). Returns what runs before the loop.
    pub(super) fn copy_per_iteration(
        &mut self,
        loop_: &mut ast::ForStmt,
        declaration: &ast::VarDecl,
        labels: &[(swc_common::Span, ast::Ident)],
    ) -> Vec<ast::Stmt> {
        let (steps, variables) = Uses::of_loop(declaration, loop_, self.generator.is_some());
        let Some(copy) = steps.iter().position(|step| *step == Step::Copy) else {
            return Vec::new();
        };
        let prefix = self.analysis.names.prefix("head");
        let ident =
            |suffix: &str| ast::Ident::new_no_ctxt(format!("{prefix}{suffix}").into(), DUMMY_SP);
        let variables: Vec<_> = (variables.into_iter())
            .enumerate()
            .map(|(index, variable)| {
                let name = ast::Ident::new_no_ctxt(format!("{prefix}{index}").into(), DUMMY_SP);
                (name, variable)
            })
            .collect();
        let started = ident("started");
        let mut carried: Vec<_> = (variables.iter())
            .map(|(next, variable)| declare(next.clone(), variable.clone()))
            .collect();

        let mut body = loop_.body.take();
        let label = ident("body");
        body.visit_mut_with(&mut Continues {
            labels,
            body: label.clone(),
            nested: false,
        });
        let mut stmts = Vec::new();
        for step in &steps[copy..] {
            match step {
                Step::Copy => stmts.extend(
                    (variables.iter())
                        .map(|(next, variable)| declare(variable.clone(), next.clone())),
                ),
                Step::Update => {
                    if let Some(update) = loop_.update.take() {
                        carried.push(
                            false
                                .into_var_decl(ast::VarDeclKind::Let, started.clone().into())
                                .into(),
                        );
                        stmts.push(when(started.clone(), update.into_stmt()));
                        stmts.push(
                            true.make_assign_to(ast::AssignOp::Assign, started.clone().into())
                                .into_stmt(),
                        );
                    }
                }
                Step::Test => {
                    if let Some(test) = loop_.test.take() {
                        let ended = ast::UnaryExpr {
                            span: DUMMY_SP,
                            op: ast::UnaryOp::Bang,
                            arg: test,
                        };
                        stmts.push(when(ended, ast::BreakStmt::default()));
                    }
                }
                Step::Body => stmts.push(
                    ast::LabeledStmt {
                        span: DUMMY_SP,
                        label: label.clone(),
                        body: body.take(),
                    }
                    .into(),
                ),
                Step::Keep => stmts.extend(
                    variables
                        .iter()
                        .cloned()
                        .map(|(next, variable)| assign(next, variable)),
                ),
            }
        }
        let iteration = block(stmts).into();
        if copy == 0 {
            *loop_.body = iteration;
            return carried;
        }
        carried.push(iteration);
        carried.extend(
            variables
                .into_iter()
                .map(|(next, variable)| assign(variable, next)),
        );
        *loop_.body = block(carried).into();
        Vec::new()
    }
}
