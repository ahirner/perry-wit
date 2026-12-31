//! The declarations between a statement and its function.
use super::scopes::{self, Declared, Declarer};
use perry_parser::swc_ecma_ast as ast;
use swc_atoms::Atom;
use swc_ecma_utils::{DestructuringFinder, find_pat_ids};
use swc_ecma_visit::VisitWith;

#[derive(Default)]
pub(super) struct Blocks(Vec<(ast::Ident, Declared)>);

pub(super) fn names(pattern: &impl VisitWith<DestructuringFinder<ast::Ident>>) -> Vec<ast::Ident> {
    find_pat_ids(pattern)
}

pub(super) fn declarations(statements: &[ast::Stmt]) -> impl Iterator<Item = &ast::Decl> + Clone {
    statements.iter().filter_map(|statement| {
        let mut statement = statement;
        while let ast::Stmt::Labeled(labeled) = statement {
            statement = &labeled.body;
        }
        statement.as_decl()
    })
}

/// The name of a function that Annex B lets a block share with a `var`.
pub(super) fn plain_function(declaration: &ast::Decl) -> Option<&ast::Ident> {
    let ast::FnDecl {
        ident, function, ..
    } = declaration.as_fn_decl()?;
    (function.body.is_some() && !function.is_async && !function.is_generator).then_some(ident)
}

impl Blocks {
    /// The start of the block that would be entered next, which identifies it to [Self::leave].
    pub(super) fn block(&self) -> usize {
        self.0.len()
    }

    pub(super) fn leave(&mut self, block: usize) {
        self.0.truncate(block);
    }

    pub(super) fn declare(&mut self, names: impl IntoIterator<Item = ast::Ident>, by: Declarer) {
        let block = self.block();
        let declared = names.into_iter().map(|name| (name, Declared { block, by }));
        self.0.extend(declared);
    }

    /// Functions of a function body are its `var`s.
    pub(super) fn enter_body<'s>(&mut self, body: impl Iterator<Item = &'s ast::Decl>) {
        self.enter(body.filter(|declaration| !declaration.is_fn_decl()));
    }

    pub(super) fn enter<'s>(&mut self, declarations: impl Iterator<Item = &'s ast::Decl>) -> usize {
        let block = self.block();
        for declaration in declarations {
            let (names, by) = match declaration {
                ast::Decl::Var(d) if d.kind != ast::VarDeclKind::Var => {
                    (names(&**d), Declarer::Lexical)
                }
                ast::Decl::Using(d) => (names(&**d), Declarer::Lexical),
                ast::Decl::Class(d) => (vec![d.ident.clone()], Declarer::Lexical),
                ast::Decl::Fn(d) if d.function.body.is_some() => {
                    match plain_function(declaration) {
                        Some(name) => (vec![name.clone()], Declarer::Function),
                        None => (vec![d.ident.clone()], Declarer::Lexical),
                    }
                }
                _ => continue,
            };
            let declared = names.into_iter().map(|name| (name, Declared { block, by }));
            self.0.extend(declared);
        }
        block
    }

    /// A `var` in a `catch` can share the name of a plain parameter.
    pub(super) fn enter_catch(&mut self, clause: &ast::CatchClause) -> usize {
        let block = self.block();
        let by = match &clause.param {
            Some(ast::Pat::Ident(_)) => Declarer::Caught,
            _ => Declarer::Lexical,
        };
        self.declare(names(&clause.param), by);
        block
    }

    fn named(&self, name: &Atom) -> Vec<Declared> {
        let named = self.0.iter().filter(|(other, _)| other.sym == *name);
        named.map(|&(_, declared)| declared).collect()
    }

    pub(super) fn caught(&self, name: &Atom) -> impl Iterator<Item = &ast::Ident> {
        let caught = self
            .0
            .iter()
            .filter(|(_, d)| matches!(d.by, Declarer::Caught));
        caught
            .map(|(other, _)| other)
            .filter(move |other| other.sym == *name)
    }

    pub(super) fn admits_var(&self, name: &Atom) -> bool {
        scopes::admits_var(&self.named(name), None)
    }

    pub(super) fn function_is_var(&self, name: &Atom, block: usize) -> bool {
        scopes::admits_var(&self.named(name), Some(block))
    }
}
