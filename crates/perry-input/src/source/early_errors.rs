//! Early errors that the parser accepts.
use super::{
    blocks::{Blocks, declarations, names, plain_function},
    scopes::Declarer,
};
use perry_parser::swc_ecma_ast as ast;
use std::collections::{HashMap, HashSet};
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

    fn reject_repeated(&mut self, params: &[ast::Ident]) {
        let mut seen = HashSet::new();
        if let Some(repeated) = params.iter().find(|param| !seen.insert(&param.sym)) {
            self.report(
                repeated.span,
                "Duplicate parameter name not allowed in this context",
            );
        }
    }

    fn activation(
        &mut self,
        params: Vec<ast::Ident>,
        sloppy: bool,
        home: Super,
        node: &impl VisitWith<Self>,
    ) {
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
        let params = names(&function.params);
        if !sloppy || home != Super::None || !function.params.iter().all(|p| p.pat.is_ident()) {
            self.reject_repeated(&params);
        }
        self.activation(params, sloppy, home, function);
    }

    /// Only `var` declares in the body of another statement.
    fn body(&mut self, statement: &ast::Stmt) {
        let mut inner = statement;
        while let ast::Stmt::Labeled(labeled) = inner {
            inner = &labeled.body;
        }
        if let ast::Stmt::Decl(declaration) = inner
            && !matches!(declaration, ast::Decl::Var(var) if var.kind == ast::VarDeclKind::Var)
        {
            self.report(inner.span(), "Declaration is not allowed");
        }
    }

    /// In sloppy code a plain function also declares under an `if` or a label (ECMAScript
    /// Annex B.3.1 and B.3.3).
    fn arm(&mut self, statement: &ast::Stmt) {
        let function = statement.as_decl().and_then(plain_function);
        if !self.sloppy || function.is_none() {
            self.body(statement);
        }
    }
}

impl Visit for EarlyErrors {
    fn visit_function_body(&mut self, body: &ast::FunctionBody) {
        self.blocks.enter_body(declarations(&body.stmts));
        body.visit_children_with(self);
    }

    fn visit_assign_pat_prop(&mut self, prop: &ast::AssignPatProp) {
        use ast::EsReserved;
        if !self.sloppy
            && (prop.key.is_reserved_in_strict_bind() || prop.key.is_reserved_in_strict_mode(false))
        {
            self.report(prop.key.span(), "Invalid shorthand binding in strict mode");
        }
        prop.visit_children_with(self);
    }

    fn visit_stmt(&mut self, statement: &ast::Stmt) {
        match statement {
            ast::Stmt::If(choice) => {
                self.arm(&choice.cons);
                choice.alt.iter().for_each(|arm| self.arm(arm));
            }
            ast::Stmt::Labeled(labeled) if !labeled.body.is_labeled() => {
                self.arm(&labeled.body);
            }
            ast::Stmt::For(each) => self.body(&each.body),
            ast::Stmt::ForIn(each) => self.body(&each.body),
            ast::Stmt::ForOf(each) => self.body(&each.body),
            ast::Stmt::While(each) => self.body(&each.body),
            ast::Stmt::DoWhile(each) => self.body(&each.body),
            ast::Stmt::With(with) => self.body(&with.body),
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
        let params = names(&arrow.params);
        self.reject_repeated(&params);
        self.activation(params, sloppy, self.home, arrow);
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
                let params = names(&constructor.params);
                self.reject_repeated(&params);
                self.activation(params, self.sloppy, home, constructor);
            }
            ast::ClassMember::Method(method) => {
                method.key.visit_with(self);
                self.function(&method.function, Super::Property);
            }
            ast::ClassMember::PrivateMethod(method) => {
                self.function(&method.function, Super::Property);
            }
            _ => self.activation(Vec::new(), self.sloppy, Super::Property, member),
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

pub(super) fn is_strict<'s>(statements: impl IntoIterator<Item = &'s ast::Stmt>) -> bool {
    let directives = statements
        .into_iter()
        .take_while(|s| s.can_precede_directive());
    directives.into_iter().any(ast::Stmt::is_use_strict)
}
