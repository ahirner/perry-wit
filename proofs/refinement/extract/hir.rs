use super::{
    Name, Names,
    data::{Block, Constant, Expr, Fields, Hir, Kind, Leaf, Operator, Relation},
};
use indexmap::IndexMap;
use perry_hir::{
    analysis::{collect_local_refs_expr, collect_local_refs_stmt},
    ir::{self, BinaryOp, Class, CompareOp, LogicalOp, ObjectPart, Param, Stmt, UnaryOp, UpdateOp},
    types::Type,
    walker::{stmt_any_expr, stmt_for_each_child, walk_expr_children},
};
use perry_input::{
    Program,
    hir_compat::{RuntimeCall, checked_local, runtime_call, tdz_message},
    names::{runtime_member, strip_module_prefix},
    services::Runtime,
};
use perry_mir::ErrorKind;
use std::collections::{BTreeSet, HashMap, HashSet};

mod body;
mod loops;

/// The most statements in one function. Transport and validation recurse over them.
pub(super) const LONGEST: usize = 2_000;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Origin {
    Declared,
    /// A function of the embedded library that implements an operation of the language.
    Operation(Runtime),
    Closure,
}

/// The part of a function or closure that other functions depend on.
pub(super) struct Interface {
    pub(super) origin: Origin,
    /// The variables of enclosing functions that the body uses, except module variables.
    pub(super) captures: Vec<u32>,
    /// Whether the value of each parameter matters. Calls omit every other argument.
    /// A function that can tell how many arguments it gets has no list.
    pub(super) reads: Option<Vec<bool>>,
    /// The kind to which the host converts each argument of an export.
    pub(super) converted: Vec<Option<Kind>>,
}

#[derive(Default)]
pub(super) struct Interfaces {
    /// By ID. A shared ID has no entry.
    codes: HashMap<u32, Interface>,
    /// The captured variables that change or that a closure captures before their declaration.
    cells: HashSet<u32>,
}

impl Interfaces {
    pub(super) fn get(&self, id: &u32) -> Option<&Interface> {
        self.codes.get(id)
    }

    pub(super) fn cell(&self, id: u32) -> bool {
        self.cells.contains(&id)
    }
}

pub(super) struct Code<'a> {
    pub(super) id: u32,
    pub(super) offset: u32,
    params: &'a [Param],
    body: &'a [Stmt],
    synchronous: bool,
}

pub(super) struct Module<'a> {
    classes: &'a [Class],
    pub(super) codes: Vec<Code<'a>>,
    pub(super) interfaces: Interfaces,
    globals: IndexMap<u32, Global>,
    locals: Locals<'a>,
}

#[derive(Clone, Copy)]
enum Global {
    Variable,
    Function { id: u32, mutable: bool },
    Closure(u32),
}

impl Global {
    fn declaration(stmt: &Stmt) -> Option<(u32, Self)> {
        let Stmt::Let {
            id,
            mutable,
            lexical,
            init,
            ..
        } = stmt
        else {
            return None;
        };
        let value = match init {
            Some(ir::Expr::FuncRef(f)) if *lexical => Self::Function {
                id: *f,
                mutable: *mutable,
            },
            Some(ir::Expr::Closure {
                func_id,
                captures_this: false,
                captures_new_target: false,
                ..
            }) if *lexical => Self::Closure(*func_id),
            _ => Self::Variable,
        };
        Some((*id, value))
    }

    fn function(self) -> Option<u32> {
        match self {
            Self::Variable => None,
            Self::Function { id, .. } | Self::Closure(id) => Some(id),
        }
    }
}

#[derive(Default)]
struct Locals<'a> {
    /// The name of each variable with a declaration.
    declared: HashMap<u32, &'a str>,
    /// A `var` or a generator repeats the declaration of a variable to assign it.
    repeated: HashSet<u32>,
    assigned: HashSet<u32>,
    captured: HashSet<u32>,
    /// The variables that a closure captures before their declaration.
    early: HashSet<u32>,
    /// The lexical variables among them. An access before the declaration throws.
    guarded: HashSet<u32>,
}

impl<'a> Locals<'a> {
    fn declare(&mut self, stmt: &'a Stmt) {
        match stmt {
            Stmt::Let { id, name, .. } => {
                if self.declared.insert(*id, name).is_some() {
                    self.repeated.insert(*id);
                }
            }
            Stmt::PreallocateTdzBoxes(ids) => self.guarded.extend(ids),
            _ => {}
        }
    }

    fn declare_nested(&mut self, stmt: &'a Stmt) {
        stmt_for_each_child(stmt, &mut |child| {
            self.declare(child);
            self.declare_nested(child);
        });
    }

    fn capture(&mut self, captures: &[u32]) {
        self.captured.extend(captures);
        let undeclared = |id: &&u32| !self.declared.contains_key(id);
        self.early.extend(captures.iter().filter(undeclared));
    }

    fn changes(&self, id: u32) -> bool {
        self.assigned.contains(&id) || self.repeated.contains(&id)
    }

    fn cells(&self) -> HashSet<u32> {
        let changing = self.captured.iter().filter(|id| self.changes(**id));
        let early = (self.early.iter()).filter(|id| self.declared.contains_key(id));
        (changing.chain(early).chain(&self.guarded))
            .copied()
            .collect()
    }

    /// What an access to the variable before its declaration throws.
    fn guard(&self, id: u32) -> Option<String> {
        let guarded = self.guarded.contains(&id);
        let name = self.declared.get(&id).filter(|_| guarded)?;
        Some(tdz_message(strip_module_prefix(name)))
    }
}

impl<'a> Module<'a> {
    pub(super) fn new(program: &'a Program<'_, '_>) -> Self {
        let bodies = &program.source.bodies;
        let mut module = Self {
            classes: &bodies.classes,
            codes: Vec::new(),
            interfaces: Interfaces::default(),
            globals: bodies.init.iter().filter_map(Global::declaration).collect(),
            locals: Locals::default(),
        };
        for f in &bodies.functions {
            let code = Code {
                id: f.id,
                offset: f.byte_offset,
                params: &f.params,
                body: &f.body,
                synchronous: !f.is_async && !f.is_generator,
            };
            let operation = [
                Runtime::OrdinaryGet,
                Runtime::AssignProperty,
                Runtime::AssignIndexedProperty,
                Runtime::LooseEqual,
            ]
            .into_iter()
            .find(|operation| runtime_member(&f.name) == Some(operation.name()));
            let interface = Interface {
                origin: operation.map_or(Origin::Declared, Origin::Operation),
                captures: module.outer(&f.captures),
                reads: reads(&f.params, &f.body),
                converted: f.params.iter().map(converted).collect(),
            };
            module.define(code, interface);
        }
        module.nested(&bodies.init);
        let mut uses = HashMap::new();
        for code in &module.codes {
            *uses.entry(code.id).or_insert(0) += 1;
        }
        module.interfaces.codes.retain(|id, _| uses[id] == 1);
        module.interfaces.cells = module.locals.cells();
        for (id, value) in &mut module.globals {
            let Some(code) = value.function() else {
                continue;
            };
            let bare = module
                .interfaces
                .get(&code)
                .is_some_and(|f| f.captures.is_empty());
            if !bare || module.locals.changes(*id) {
                *value = Global::Variable;
            }
        }
        module
    }

    pub(super) fn constants(&self) -> Vec<Constant> {
        self.globals
            .iter()
            .filter_map(|(&local, value)| Some(Constant::new(local, value.function()?)))
            .collect()
    }

    fn outer(&self, captures: &[u32]) -> Vec<u32> {
        let outer = |id: &u32| !self.globals.contains_key(id);
        captures.iter().copied().filter(outer).collect()
    }

    fn define(&mut self, code: Code<'a>, interface: Interface) {
        self.interfaces.codes.insert(code.id, interface);
        let body = code.body;
        self.codes.push(code);
        self.nested(body);
    }

    fn nested(&mut self, body: &'a [Stmt]) {
        for stmt in body {
            self.locals.declare_nested(stmt);
            stmt_any_expr(stmt, &mut |expr| {
                self.expression(expr);
                false
            });
            self.locals.declare(stmt);
        }
    }

    /// Whether an assignment leaves a variable of the module unchanged. One to a `const` throws.
    fn holds(&self, variable: u32, value: &ir::Expr) -> bool {
        match (self.globals.get(&variable), value) {
            (Some(Global::Function { id, mutable: true }), ir::Expr::FuncRef(f)) => id == f,
            _ => false,
        }
    }

    fn expression(&mut self, expr: &'a ir::Expr) {
        match expr {
            ir::Expr::LocalSet(id, value) if self.holds(*id, value) => {}
            ir::Expr::LocalSet(id, _) | ir::Expr::Update { id, .. } => {
                self.locals.assigned.insert(*id);
            }
            _ => {}
        }
        if let ir::Expr::Closure {
            func_id,
            byte_offset,
            params,
            body,
            captures,
            captures_this,
            captures_new_target,
            is_async,
            is_generator,
            ..
        } = expr
        {
            self.locals.capture(captures);
            let code = Code {
                id: *func_id,
                offset: *byte_offset,
                params,
                body,
                synchronous: !is_async && !is_generator && !captures_this && !captures_new_target,
            };
            let interface = Interface {
                origin: Origin::Closure,
                captures: self.outer(captures),
                reads: (!params.iter().any(counts)).then(|| vec![true; params.len()]),
                converted: params.iter().map(converted).collect(),
            };
            self.define(code, interface);
        }
        walk_expr_children(expr, &mut |child| self.expression(child));
    }
}

fn counts(p: &Param) -> bool {
    p.is_rest || p.arguments_object.is_some()
}

/// The default value of a parameter. Perry gives an optional parameter the default `undefined`.
fn default(p: &Param) -> Option<&ir::Expr> {
    p.default.as_ref().filter(|_| !p.optional)
}

fn converted(p: &Param) -> Option<Kind> {
    match p.ty {
        _ if p.optional => None,
        Type::Boolean => Some(Kind::Boolean),
        Type::Number => Some(Kind::Number),
        Type::String => Some(Kind::Text),
        Type::BigInt => Some(Kind::BigInt),
        _ => None,
    }
}

fn reads(params: &[Param], body: &[Stmt]) -> Option<Vec<bool>> {
    let (mut read, mut visited) = (Vec::new(), HashSet::new());
    for default in params.iter().filter_map(default) {
        collect_local_refs_expr(default, &mut read, &mut visited);
    }
    for stmt in body {
        collect_local_refs_stmt(stmt, &mut read, &mut visited);
    }
    let matters = |p: &Param| default(p).is_some() || read.contains(&p.id);
    (!params.iter().any(counts)).then(|| params.iter().map(matters).collect())
}

/// Whether a parameter holds exactly the argument of its position.
fn plain(p: &Param) -> bool {
    !counts(p) && default(p).is_none() && p.decorators.is_empty()
}

struct Capture<'a> {
    module: &'a Module<'a>,
    names: &'a mut Names,
    temporaries: usize,
    statements: usize,
    cells: Vec<usize>,
    /// The `var` variables of the function.
    hoisted: BTreeSet<u32>,
    jumps: Vec<loops::Jumps<'a>>,
}

pub(super) fn unary(op: UnaryOp) -> &'static str {
    match op {
        UnaryOp::Neg => "unary -",
        UnaryOp::Pos => "unary +",
        UnaryOp::BitNot => "~",
        UnaryOp::Not => "!",
    }
}

/// The body is `Unsupported` if the capture does not know all of its syntax.
pub(super) fn extract<'a>(module: &'a Module<'a>, code: &Code<'a>, names: &'a mut Names) -> Hir {
    let symbol = names.insert_full(Name::Function(code.id)).0;
    let mut capture = Capture {
        module,
        names,
        temporaries: 0,
        statements: 0,
        cells: Vec::new(),
        hoisted: BTreeSet::new(),
        jumps: Vec::new(),
    };
    let interface = module.interfaces.get(&code.id);
    let captures = interface.map_or(&[][..], |interface| &interface.captures);
    let body = interface.and_then(|_| capture.body(code));
    Hir {
        exports: Vec::new(),
        converted: interface.map(|i| i.converted.clone()).unwrap_or_default(),
        symbol,
        captures: captures.iter().map(|&id| id as usize).collect(),
        params: code.params.iter().map(|p| p.id as usize).collect(),
        private: capture.cells,
        body: body.unwrap_or(Block::Unsupported),
    }
}
