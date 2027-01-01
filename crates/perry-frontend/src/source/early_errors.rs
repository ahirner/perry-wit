//! Early errors that the parser accepts.
use super::{
    blocks::{Blocks, declarations, names, plain_function},
    scopes::Declarer,
    scripts::is_strict,
};
use perry_parser::swc_ecma_ast as ast;
use std::collections::HashMap;
use swc_atoms::Atom;
use swc_common::{Span, Spanned};
use swc_ecma_visit::{Visit, VisitWith};

/// The uses of `super` that a function allows.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Super {
    None,
    Property,
    Call,
}

#[derive(Copy, Clone)]
enum PrivateSlot {
    Complete,
    Getter(bool),
    Setter(bool),
}

struct EarlyErrors {
    sloppy: bool,
    blocks: Blocks,
    home: Super,
    derived: bool,
    private: Vec<HashMap<Atom, PrivateSlot>>,
    first: Option<(Span, String)>,
}

pub(super) fn first(module: &ast::Module, sloppy: bool) -> Option<(Span, String)> {
    let mut errors = EarlyErrors {
        sloppy,
        blocks: Blocks::default(),
        home: Super::None,
        derived: false,
        private: Vec::new(),
        first: None,
    };
    let declarations = module.body.iter().filter_map(|item| match item {
        ast::ModuleItem::Stmt(statement) => statement.as_decl(),
        ast::ModuleItem::ModuleDecl(ast::ModuleDecl::ExportDecl(export)) => Some(&export.decl),
        _ => None,
    });
    errors.blocks.enter_body(declarations);
    module.visit_children_with(&mut errors);
    errors.first
}

impl EarlyErrors {
    fn report(&mut self, span: Span, message: impl Into<String>) {
        self.first.get_or_insert_with(|| (span, message.into()));
    }

    fn activation(
        &mut self,
        params: Vec<ast::Ident>,
        unique: bool,
        sloppy: bool,
        home: Super,
        node: &impl VisitWith<Self>,
    ) {
        let repeated =
            (1..params.len()).find(|&i| params[..i].iter().any(|p| p.sym == params[i].sym));
        if let Some(index) = repeated.filter(|_| unique) {
            self.report(
                params[index].span,
                "Duplicate parameter name not allowed in this context",
            );
        }
        let blocks = std::mem::take(&mut self.blocks);
        let outer = (self.home, self.sloppy);
        (self.home, self.sloppy) = (home, sloppy);
        self.blocks.declare(params, Declarer::Parameter);
        node.visit_children_with(self);
        self.blocks = blocks;
        (self.home, self.sloppy) = outer;
    }

    fn function(&mut self, function: &ast::Function, home: Super) {
        let strict = (function.body.iter()).any(|body| is_strict(&body.stmts));
        let sloppy = self.sloppy && !strict;
        let simple = function.params.iter().all(|param| param.pat.is_ident());
        let unique = !sloppy || !simple || home != Super::None;
        self.activation(names(&function.params), unique, sloppy, home, function);
    }

    /// Only `var` declares in the body of another statement, and in sloppy code a plain function
    /// does under an `if` or a label (ECMAScript Annex B.3.1 and B.3.3).
    fn body(&mut self, statement: &ast::Stmt, holds_function: bool) {
        let mut inner = statement;
        while let ast::Stmt::Labeled(labeled) = inner {
            inner = &labeled.body;
        }
        let allowed = match inner {
            ast::Stmt::Decl(ast::Decl::Var(var)) => var.kind == ast::VarDeclKind::Var,
            ast::Stmt::Decl(declaration) => {
                let direct = std::ptr::eq(inner, statement);
                self.sloppy && holds_function && direct && plain_function(declaration).is_some()
            }
            _ => true,
        };
        if !allowed {
            self.report(inner.span(), "Declaration is not allowed");
        }
    }
}

impl Visit for EarlyErrors {
    fn visit_function_body(&mut self, body: &ast::FunctionBody) {
        self.blocks.enter_body(declarations(&body.stmts));
        body.visit_children_with(self);
    }

    fn visit_stmt(&mut self, statement: &ast::Stmt) {
        match statement {
            ast::Stmt::If(choice) => {
                self.body(&choice.cons, true);
                choice.alt.iter().for_each(|arm| self.body(arm, true));
            }
            ast::Stmt::Labeled(labeled) if !labeled.body.is_labeled() => {
                self.body(&labeled.body, true);
            }
            ast::Stmt::For(each) => self.body(&each.body, false),
            ast::Stmt::ForIn(each) => self.body(&each.body, false),
            ast::Stmt::ForOf(each) => self.body(&each.body, false),
            ast::Stmt::While(each) => self.body(&each.body, false),
            ast::Stmt::DoWhile(each) => self.body(&each.body, false),
            ast::Stmt::With(with) => self.body(&with.body, false),
            _ => {}
        }
        let outer = self.blocks.block();
        statement.visit_children_with(self);
        self.blocks.leave(outer);
    }

    fn visit_block_stmt(&mut self, block: &ast::BlockStmt) {
        let entered = self.blocks.enter(declarations(&block.stmts));
        block.visit_children_with(self);
        self.blocks.leave(entered);
    }

    fn visit_switch_stmt(&mut self, switch: &ast::SwitchStmt) {
        self.blocks.enter(
            switch
                .cases
                .iter()
                .flat_map(|case| declarations(&case.cons)),
        );
        switch.visit_children_with(self);
    }

    fn visit_catch_clause(&mut self, clause: &ast::CatchClause) {
        let outer = self.blocks.enter_catch(clause);
        clause.visit_children_with(self);
        self.blocks.leave(outer);
    }

    fn visit_var_decl(&mut self, declaration: &ast::VarDecl) {
        let declared = names(declaration);
        if declaration.kind != ast::VarDeclKind::Var {
            self.blocks.declare(declared, Declarer::Lexical);
        } else if let Some(name) = (declared.iter()).find(|name| !self.blocks.admits_var(&name.sym))
        {
            let message = format!("Identifier '{}' has already been declared", name.sym);
            self.report(name.span, message);
        }
        declaration.visit_children_with(self);
    }

    fn visit_fn_decl(&mut self, declaration: &ast::FnDecl) {
        self.function(&declaration.function, Super::None);
    }

    fn visit_fn_expr(&mut self, expr: &ast::FnExpr) {
        self.function(&expr.function, Super::None);
    }

    fn visit_arrow_expr(&mut self, arrow: &ast::ArrowExpr) {
        let strict = (arrow.body.as_function_body()).is_some_and(|body| is_strict(&body.stmts));
        let sloppy = self.sloppy && !strict;
        self.activation(names(&arrow.params), true, sloppy, self.home, arrow);
    }

    fn visit_prop(&mut self, prop: &ast::Prop) {
        let (key, function) = match prop {
            ast::Prop::Getter(getter) => (&getter.key, &getter.function),
            ast::Prop::Setter(setter) => (&setter.key, &setter.function),
            ast::Prop::Method(method) => (&method.key, &method.function),
            _ => return prop.visit_children_with(self),
        };
        key.visit_with(self);
        self.function(function, Super::Property);
    }

    fn visit_class(&mut self, class: &ast::Class) {
        let outer = (self.derived, self.sloppy);
        (self.derived, self.sloppy) = (class.super_class.is_some(), false);
        class.visit_children_with(self);
        (self.derived, self.sloppy) = outer;
    }

    fn visit_class_member(&mut self, member: &ast::ClassMember) {
        match member {
            ast::ClassMember::Constructor(constructor) => {
                let home = if self.derived {
                    Super::Call
                } else {
                    Super::Property
                };
                self.activation(names(&constructor.params), true, false, home, constructor);
            }
            ast::ClassMember::Method(method) => {
                method.key.visit_with(self);
                self.function(&method.function, Super::Property);
            }
            ast::ClassMember::PrivateMethod(method) => {
                self.function(&method.function, Super::Property);
            }
            _ => self.activation(Vec::new(), false, false, Super::Property, member),
        }
    }

    fn visit_super(&mut self, keyword: &ast::Super) {
        if self.home == Super::None {
            self.report(keyword.span, "'super' keyword unexpected here");
        }
    }

    fn visit_call_expr(&mut self, call: &ast::CallExpr) {
        match &call.callee {
            ast::Callee::Super(keyword) if self.home != Super::Call => {
                self.report(keyword.span, "'super' keyword unexpected here");
            }
            ast::Callee::Import(import) if call.args.iter().any(|arg| arg.spread.is_some()) => {
                self.report(import.span, "import() does not take a spread argument");
            }
            _ => {}
        }
        call.visit_children_with(self);
    }

    fn visit_new_expr(&mut self, new: &ast::NewExpr) {
        let mut callee = &*new.callee;
        while let ast::Expr::Member(member) = callee {
            callee = &member.obj;
        }
        if let ast::Expr::Call(call) = callee
            && call.callee.is_import()
        {
            self.report(call.span, "Cannot use new with import");
        }
        new.visit_children_with(self);
    }

    fn visit_class_members(&mut self, body: &[ast::ClassMember]) {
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
                    _ => self.report(
                        key.span,
                        format!("Private name '#{}' has already been declared", key.name),
                    ),
                }
            }
        }
        self.private.push(names);
        body.visit_children_with(self);
        self.private.pop();
    }

    fn visit_private_name(&mut self, key: &ast::PrivateName) {
        if !self
            .private
            .iter()
            .rev()
            .any(|scope| scope.contains_key(&key.name))
        {
            self.report(
                key.span,
                format!("Private name '#{}' is not declared", key.name),
            );
        }
    }

    fn visit_unary_expr(&mut self, expr: &ast::UnaryExpr) {
        if expr.op == ast::UnaryOp::Delete {
            let member = match super::operand(&expr.arg).expr {
                ast::Expr::Member(m) => Some(m),
                ast::Expr::OptChain(chain) => chain.base.as_member(),
                _ => None,
            };
            if let Some(ast::MemberProp::PrivateName(key)) = member.map(|m| &m.prop) {
                self.report(
                    key.span,
                    format!("Cannot delete private name '#{}'", key.name),
                );
            }
        }
        expr.visit_children_with(self);
    }
}
