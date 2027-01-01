//! Sloppy scripts written as strict code of the same meaning.
use super::{
    blocks::{Blocks, declarations, names, plain_function},
    module_binding_name,
    scopes::Declarer,
};
use super::{early_errors::is_strict, parser};
use perry_parser::swc_ecma_ast as ast;
use rustc_hash::FxHashMap;
use std::collections::HashSet;
use swc_atoms::Atom;
use swc_common::{GLOBALS, Globals, Mark, Span, Spanned, SyntaxContext, util::take::Take};
use swc_ecma_transforms_base::{rename::rename, resolver};
use swc_ecma_utils::{ExprFactory, extract_var_ids};
use swc_ecma_visit::{VisitMut, VisitMutWith};

impl Script {
    pub(crate) fn parse(
        source: &str,
        identity: &str,
    ) -> perry_wit_diagnostics::Result<ast::Module> {
        let (mut module, sloppy) = parser::parse(source, identity)?;
        if sloppy {
            Self::desugar(&mut module);
        }
        Ok(module)
    }
    /// A function declared in a block, in an arm of an `if` or in a `switch` also assigns a `var` of the
    /// enclosing function where its declaration stands, unless a parameter or a binding of an
    /// enclosing block has its name (ECMAScript Annex B.3.2 to B.3.4). A statement `eval("text")` is
    /// the block of its text, and its functions are `var`s.
    fn desugar(module: &mut ast::Module) -> bool {
        GLOBALS.set(&Globals::new(), || {
            let unresolved = Mark::new();
            module.visit_mut_with(&mut PlaceFunctions);
            module.visit_mut_with(&mut resolver(unresolved, Mark::new(), true));
            let items = module.body.drain(..);
            let mut body: Vec<_> = items.filter_map(ast::ModuleItem::stmt).collect();
            let functions = body.iter().filter_map(|s| s.as_decl()?.as_fn_decl());
            let mut script = Script {
                unresolved: SyntaxContext::empty().apply_mark(unresolved),
                blocks: Blocks::default(),
                functions: functions
                    .map(|function| function.ident.sym.clone())
                    .collect(),
                replaced: HashSet::new(),
                locals: FxHashMap::default(),
            };
            script.body(&mut body);
            for statement in &mut body {
                Self::inline_eval(statement, EvalScope::Global(&script));
            }
            module.body = body.into_iter().map(ast::ModuleItem::Stmt).collect();
            module.visit_mut_with(&mut rename(&script.locals));
            let mut clear = ClearContexts {
                unresolved: script.unresolved,
                external: false,
            };
            module.visit_mut_with(&mut clear);
            !clear.external
        })
    }
}
#[derive(Default)]
pub(crate) struct ClearContexts {
    unresolved: SyntaxContext,
    external: bool,
}
impl VisitMut for ClearContexts {
    fn visit_mut_this_expr(&mut self, _: &mut ast::ThisExpr) {
        self.external = true;
    }
    fn visit_mut_syntax_context(&mut self, context: &mut SyntaxContext) {
        self.external |= *context == self.unresolved;
        *context = SyntaxContext::empty();
    }
}

/// Each parser invocation numbers its positions from 1.
pub(crate) struct Rebase(pub(crate) u32);
impl VisitMut for Rebase {
    fn visit_mut_span(&mut self, span: &mut Span) {
        if !span.is_dummy() {
            span.lo.0 += self.0;
            span.hi.0 += self.0;
        }
    }
}

/// Puts a function that is an arm into a block and takes a function out of its labels.
struct PlaceFunctions;
impl VisitMut for PlaceFunctions {
    fn visit_mut_stmt(&mut self, statement: &mut ast::Stmt) {
        statement.visit_mut_children_with(self);
        if let ast::Stmt::Labeled(labeled) = statement
            && labeled.body.as_decl().and_then(plain_function).is_some()
        {
            *statement = *labeled.body.take();
        }
    }

    fn visit_mut_if_stmt(&mut self, statement: &mut ast::IfStmt) {
        statement.visit_mut_children_with(self);
        for arm in std::iter::once(&mut statement.cons).chain(&mut statement.alt) {
            if arm.as_decl().and_then(plain_function).is_some() {
                **arm = ast::Stmt::Block(ast::BlockStmt {
                    span: arm.span(),
                    stmts: vec![*arm.take()],
                    ..Default::default()
                });
            }
        }
    }
}

pub(crate) enum EvalScope<'a> {
    Direct(&'a Script),
    Global(&'a Script),
    Isolated(SyntaxContext),
}

pub(crate) struct Script {
    unresolved: SyntaxContext,
    blocks: Blocks,
    /// The functions of the script, whose names a `var` of a module cannot share.
    functions: Vec<Atom>,
    /// The offsets of the functions that a later one of the same block replaces.
    replaced: HashSet<u32>,
    /// The bindings whose name now belongs to a `var`.
    locals: FxHashMap<ast::Id, Atom>,
}

pub(super) fn constant_text(expr: &ast::Expr) -> Option<String> {
    match expr.unwrap_parens() {
        ast::Expr::Lit(ast::Lit::Str(text)) => text.value.as_str().map(str::to_owned),
        ast::Expr::Bin(sum) if sum.op == ast::BinaryOp::Add => {
            Some(constant_text(&sum.left)? + &constant_text(&sum.right)?)
        }
        _ => None,
    }
}

impl Script {
    fn activation(&mut self, params: Vec<ast::Ident>, node: &mut impl VisitMutWith<Self>) {
        let blocks = std::mem::take(&mut self.blocks);
        let functions = std::mem::take(&mut self.functions);
        self.blocks.declare(params, Declarer::Parameter);
        node.visit_mut_children_with(self);
        (self.blocks, self.functions) = (blocks, functions);
    }

    fn body(&mut self, statements: &mut Vec<ast::Stmt>) {
        self.blocks.enter_body(declarations(statements));
        statements.visit_mut_with(self);
    }

    fn enter_block<'s>(&mut self, declared: impl Iterator<Item = &'s ast::Decl> + Clone) -> usize {
        let block = self.blocks.enter(declared.clone());
        let functions: Vec<_> = declared.filter_map(plain_function).collect();
        for (index, function) in functions.iter().enumerate() {
            if functions[index + 1..].iter().any(|f| f.sym == function.sym) {
                self.replaced.insert(function.span.lo.0);
            }
            if self.blocks.function_is_var(&function.sym, block) {
                self.shadow(function);
                let caught: Vec<_> = self.blocks.caught(&function.sym).cloned().collect();
                caught.iter().for_each(|parameter| self.shadow(parameter));
            }
        }
        block
    }

    fn shadow(&mut self, local: &ast::Ident) {
        let name = module_binding_name(0, &local.sym).into();
        self.locals.insert(local.to_id(), name);
    }

    fn initialize(&self, variable: ast::Ident, value: ast::Expr) -> ast::Stmt {
        match self.functions.contains(&variable.sym) {
            true => value
                .make_assign_to(ast::AssignOp::Assign, variable.into())
                .into_stmt(),
            false => value
                .into_var_decl(ast::VarDeclKind::Var, variable.into())
                .into(),
        }
    }

    /// Only closed lexical code can run an indirect eval in a local block.
    pub(crate) fn inline_eval(statement: &mut ast::Stmt, scope: EvalScope<'_>) -> Option<()> {
        let ast::Expr::Call(call) = &*statement.as_expr()?.expr else {
            return None;
        };
        let [ast::ExprOrSpread { spread: None, expr }] = &call.args[..] else {
            return None;
        };
        let target = call.callee.as_expr()?.unwrap_parens();
        let callee = if let Some(seq) = target.as_seq() {
            let (last, prefix) = seq.exprs.split_last()?;
            if !prefix.iter().all(|e| e.is_lit()) {
                return None;
            }
            last.unwrap_parens().as_ident()?
        } else {
            target.as_ident()?
        };
        if callee.sym != "eval" {
            return None;
        }
        let script = match (scope, target.is_seq()) {
            (EvalScope::Direct(s), false) | (EvalScope::Global(s), true)
                if s.unresolved == callee.ctxt =>
            {
                Some(s)
            }
            (EvalScope::Isolated(mark), true) if mark == callee.ctxt => None,
            _ => return None,
        };
        let text = constant_text(expr)?;
        if !super::parser::is_script(&text) {
            return None;
        }
        let (mut module, sloppy) = parser::parse(&text, "eval.js").ok()?;
        if !sloppy {
            return None;
        }
        if !Self::desugar(&mut module) && script.is_none() {
            return None;
        }
        let items = module.body.into_iter();
        let mut stmts: Vec<_> = items.filter_map(ast::ModuleItem::stmt).collect();
        let is_function =
            |statement: &ast::Stmt| statement.as_decl().is_some_and(ast::Decl::is_fn_decl);
        let clashes = |statement: &ast::Stmt| {
            extract_var_ids(statement).iter().any(|name| {
                script.is_none_or(|script| {
                    !script.blocks.admits_var(&name.sym)
                        || !is_function(statement) && script.functions.contains(&name.sym)
                })
            })
        };
        if stmts.iter().any(clashes) {
            return None;
        }
        stmts.sort_by_key(|statement| !is_function(statement));
        for statement in &mut stmts {
            if let ast::Stmt::Decl(ast::Decl::Fn(ast::FnDecl {
                ident, function, ..
            })) = statement
            {
                let value = ast::Expr::Fn(function.take().into());
                *statement = script?.initialize(ident.take(), value);
            }
        }
        stmts.visit_mut_with(&mut Rebase(expr.span().lo.0));
        *statement = ast::Stmt::Block(ast::BlockStmt {
            span: call.span,
            stmts,
            ..Default::default()
        });
        Some(())
    }
}

impl VisitMut for Script {
    /// The code of a class is strict.
    fn visit_mut_class(&mut self, _: &mut ast::Class) {}

    fn visit_mut_function(&mut self, function: &mut ast::Function) {
        let mut params = names(&function.params);
        params.push(ast::Ident::new_no_ctxt("arguments".into(), function.span));
        self.activation(params, function);
    }

    fn visit_mut_arrow_expr(&mut self, arrow: &mut ast::ArrowExpr) {
        self.activation(names(&arrow.params), arrow);
    }

    fn visit_mut_function_body(&mut self, body: &mut ast::FunctionBody) {
        if !is_strict(&body.stmts) {
            self.body(&mut body.stmts);
        }
    }

    fn visit_mut_stmts(&mut self, statements: &mut Vec<ast::Stmt>) {
        statements.visit_mut_children_with(self);
        for index in (0..statements.len()).rev() {
            let Some(function) = statements[index].as_decl().and_then(plain_function) else {
                continue;
            };
            let replaced = self.replaced.contains(&function.span.lo.0);
            if self.locals.contains_key(&function.to_id()) {
                let value = ast::Expr::from(function.clone());
                let variable = ast::Ident::new_no_ctxt(function.sym.clone(), function.span);
                let assignment = self.initialize(variable, value);
                statements.insert(index + 1, assignment);
            }
            if replaced {
                statements.remove(index);
            }
        }
    }

    fn visit_mut_stmt(&mut self, statement: &mut ast::Stmt) {
        let outer = self.blocks.block();
        statement.visit_mut_children_with(self);
        self.blocks.leave(outer);
        Self::inline_eval(statement, EvalScope::Direct(self));
    }

    fn visit_mut_block_stmt(&mut self, block: &mut ast::BlockStmt) {
        let entered = self.enter_block(declarations(&block.stmts));
        block.visit_mut_children_with(self);
        self.blocks.leave(entered);
    }

    fn visit_mut_switch_stmt(&mut self, switch: &mut ast::SwitchStmt) {
        self.enter_block(
            switch
                .cases
                .iter()
                .flat_map(|case| declarations(&case.cons)),
        );
        switch.visit_mut_children_with(self);
    }

    /// Reserves the names that the head of a loop declares.
    fn visit_mut_var_decl(&mut self, declaration: &mut ast::VarDecl) {
        if declaration.kind != ast::VarDeclKind::Var {
            self.blocks.declare(names(declaration), Declarer::Lexical);
        }
        declaration.visit_mut_children_with(self);
    }

    fn visit_mut_catch_clause(&mut self, clause: &mut ast::CatchClause) {
        let outer = self.blocks.enter_catch(clause);
        clause.visit_mut_children_with(self);
        self.blocks.leave(outer);
    }
}
