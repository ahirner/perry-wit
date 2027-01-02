use super::{
    Name, Names,
    data::{Block, Constant, Expr, Fields, Hir, Kind, Leaf, Operator, Relation},
};
use indexmap::IndexMap;
use perry_hir::{
    analysis::{collect_local_refs_expr, collect_local_refs_stmt},
    ir::{self, BinaryOp, Class, CompareOp, LogicalOp, ObjectPart, Param, Stmt, UnaryOp},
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
use std::collections::{HashMap, HashSet};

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
    /// A generator repeats the declaration of a variable to assign it.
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

/// Whether an assignment repeats the object as its receiver. It evaluates the object once.
fn same_place(target: &ir::Expr, receiver: &ir::Expr) -> bool {
    match (target, receiver) {
        (ir::Expr::LocalGet(a), ir::Expr::LocalGet(b)) => a == b,
        (
            ir::Expr::PropertyGet {
                object: a,
                property: p,
                ..
            },
            ir::Expr::PropertyGet {
                object: b,
                property: q,
                ..
            },
        ) => p == q && same_place(a, b),
        _ => false,
    }
}

// Perry can spell an object literal as a generated constructor. Read the
// assignments that initialize it, including the identity of each argument.
fn literal(class: &Class) -> Option<Vec<&str>> {
    let constructor = class.constructor.as_ref()?;
    let n = class.fields.len();
    if !class.name.starts_with("__AnonShape_")
        || class.extends.is_some()
        || class.extends_expr.is_some()
        || class.native_extends.is_some()
        || !class.decorators.is_empty()
        || !class.getters.is_empty()
        || !class.setters.is_empty()
        || !class.methods.is_empty()
        || !class.computed_members.is_empty()
        || constructor.body.len() != n
        || constructor.params.len() != n
    {
        return None;
    }
    class
        .fields
        .iter()
        .zip(&constructor.params)
        .zip(&constructor.body)
        .map(|((field, param), stmt)| {
            let Stmt::Expr(ir::Expr::PropertySet {
                object,
                property,
                value,
                ..
            }) = stmt
            else {
                return None;
            };
            (matches!(**object, ir::Expr::This)
                && matches!(**value, ir::Expr::LocalGet(id) if id == param.id)
                && field.name == *property
                && field.key_expr.is_none()
                && field.init.is_none()
                && field.decorators.is_empty()
                && !field.is_private
                && plain(param))
            .then_some(property.as_str())
        })
        .collect()
}

fn row(
    operands: impl IntoIterator<Item = (usize, Expr), IntoIter: DoubleEndedIterator>,
) -> Box<Fields> {
    let field = |rest, (name, operand)| Box::new(Fields::Field(name, Box::new(operand), rest));
    operands
        .into_iter()
        .rev()
        .fold(Box::new(Fields::End), field)
}

/// Pass the operands to an operation by position.
fn operate(
    operator: Operator,
    operands: impl IntoIterator<Item = Expr, IntoIter: ExactSizeIterator + DoubleEndedIterator>,
) -> Expr {
    Expr::Operate(operator, row(operands.into_iter().enumerate()))
}

fn bind(id: usize, value: Expr, body: Expr) -> Expr {
    Expr::Let(id, Box::new(value), Box::new(body))
}

fn choose(test: Expr, then: Expr, other: Expr) -> Expr {
    Expr::Conditional(Box::new(test), Box::new(then), Box::new(other))
}

struct Capture<'a> {
    module: &'a Module<'a>,
    names: &'a mut Names,
    temporaries: usize,
    statements: usize,
    cells: Vec<usize>,
}

impl Capture<'_> {
    fn name(&mut self, name: Name) -> usize {
        self.names.insert_full(name).0
    }

    fn property(&mut self, key: &str) -> usize {
        self.name(Name::Property(key.to_owned()))
    }

    /// A property that holds data in every object. `__proto__` is an accessor.
    fn data(&mut self, key: &str) -> Option<usize> {
        (key != "__proto__").then(|| self.property(key))
    }

    /// A binding that no source variable can have.
    fn temporary(&mut self) -> usize {
        self.temporaries += 1;
        u32::MAX as usize + self.temporaries
    }

    fn read(&mut self, id: u32) -> Expr {
        let local = Expr::Local(id as usize);
        match self.module.globals.get(&id) {
            Some(Global::Function { id: f, .. }) => Expr::Function(self.name(Name::Function(*f))),
            Some(Global::Closure(f)) => {
                operate(Operator::Closure(self.name(Name::Function(*f))), [])
            }
            Some(Global::Variable) => operate(Operator::Get(self.name(Name::Variable(id))), []),
            None if self.module.interfaces.cell(id) => {
                let read = operate(Operator::Read, [local]);
                self.access(id, read)
            }
            None => local,
        }
    }

    /// Access a cell once its variable is initialized.
    fn access(&mut self, id: u32, access: Expr) -> Expr {
        match self.module.locals.guard(id) {
            Some(message) => {
                let ready = operate(Operator::Ready, [Expr::Local(id as usize)]);
                choose(ready, access, self.reference_error(message))
            }
            None => access,
        }
    }

    fn reference_error(&mut self, message: String) -> Expr {
        let message = Expr::Atom(Leaf::Text(self.name(Name::Text(message))));
        let error = Operator::Named(self.name(Name::Operator("new ReferenceError")));
        Expr::Throw(Box::new(operate(error, [message])))
    }

    /// A fresh cell for a variable. Without a value the variable is uninitialized.
    fn cell(&mut self, id: u32, value: Option<Expr>) -> Expr {
        self.cells.push(id as usize);
        Expr::Cell(id as usize, row(value.into_iter().enumerate()))
    }

    fn assign(&mut self, id: u32, value: Expr) -> Expr {
        match self.module.globals.get(&id) {
            // The variable already holds this function.
            Some(Global::Function { .. } | Global::Closure(_)) => value,
            Some(Global::Variable) => {
                let set = Operator::Set(self.name(Name::Variable(id)));
                self.store(value, |value| operate(set, [value]))
            }
            None if self.module.interfaces.cell(id) => {
                let written = self.temporary();
                let cell = Expr::Local(id as usize);
                let write = operate(Operator::Write, [cell, Expr::Local(written)]);
                let write = self.access(id, write);
                self.written(written, value, write)
            }
            None => Expr::Assign(id as usize, Box::new(value)),
        }
    }

    fn store(&mut self, value: Expr, write: impl FnOnce(Expr) -> Expr) -> Expr {
        let written = self.temporary();
        self.written(written, value, write(Expr::Local(written)))
    }

    /// An assignment results in the value that it writes.
    fn written(&mut self, written: usize, value: Expr, write: Expr) -> Expr {
        bind(
            written,
            value,
            bind(self.temporary(), write, Expr::Local(written)),
        )
    }

    fn set(&mut self, object: &ir::Expr, property: &str, value: &ir::Expr) -> Option<Expr> {
        let (object, value) = (self.expr(object)?, self.expr(value)?);
        let (target, set) = (self.temporary(), Operator::Set(self.data(property)?));
        let store = self.store(value, |value| operate(set, [Expr::Local(target), value]));
        Some(bind(target, object, store))
    }

    fn compare(&mut self, op: CompareOp, left: Expr, right: Expr) -> Expr {
        let absent = |e: &Expr| matches!(e, Expr::Atom(Leaf::Null | Leaf::Undefined));
        let (operator, operands) = match op {
            CompareOp::LooseEq | CompareOp::LooseNe if absent(&right) => {
                (Operator::Nullish, vec![left])
            }
            CompareOp::LooseEq | CompareOp::LooseNe if absent(&left) => {
                (Operator::Nullish, vec![right])
            }
            CompareOp::LooseEq | CompareOp::LooseNe => {
                let loose = Operator::Named(self.name(Name::Operator("==")));
                (loose, vec![left, right])
            }
            CompareOp::Eq | CompareOp::Ne => (Operator::Equal, vec![left, right]),
            CompareOp::Lt => (Operator::Compare(Relation::Less), vec![left, right]),
            CompareOp::Le => (Operator::Compare(Relation::LessEqual), vec![left, right]),
            CompareOp::Gt => (Operator::Compare(Relation::Greater), vec![left, right]),
            CompareOp::Ge => (Operator::Compare(Relation::GreaterEqual), vec![left, right]),
        };
        let compared = operate(operator, operands);
        match op {
            CompareOp::Ne | CompareOp::LooseNe => operate(Operator::Not, [compared]),
            _ => compared,
        }
    }

    fn call(&mut self, callee: &ir::Expr, args: &[ir::Expr]) -> Option<Expr> {
        let (function, reads) = match callee {
            ir::Expr::FuncRef(id) => {
                let reads = self.module.interfaces.get(id)?.reads.as_ref()?;
                let function = Expr::Function(self.name(Name::Function(*id)));
                (function, Some(reads))
            }
            // A method call also passes its receiver.
            ir::Expr::PropertyGet { .. } | ir::Expr::IndexGet { .. } => return None,
            callee => (self.expr(callee)?, None),
        };
        let mut operands = vec![function];
        for (position, arg) in args.iter().enumerate() {
            let arg = self.expr(arg)?;
            let read = reads.is_none_or(|reads| reads.get(position) == Some(&true));
            operands.push(if read {
                arg
            } else {
                bind(self.temporary(), arg, Expr::Atom(Leaf::Undefined))
            });
        }
        Some(operate(Operator::Apply, operands))
    }

    fn object<'e>(
        &mut self,
        fields: impl Iterator<Item = Option<(&'e str, &'e ir::Expr)>>,
    ) -> Option<Expr> {
        let (mut operands, mut keys) = (Vec::new(), HashSet::new());
        for field in fields {
            let (key, value) = field?;
            keys.insert(key).then_some(())?;
            operands.push((self.data(key)?, self.expr(value)?));
        }
        let shape = operands.iter().map(|(name, _)| *name).collect();
        let new = Operator::New(self.name(Name::Object(shape)));
        Some(Expr::Operate(new, row(operands)))
    }

    fn logical(&mut self, op: LogicalOp, left: &ir::Expr, right: &ir::Expr) -> Option<Expr> {
        let (left, right) = (self.expr(left)?, self.expr(right)?);
        let id = self.temporary();
        let decided = || Expr::Local(id);
        let body = match op {
            LogicalOp::And => choose(decided(), right, decided()),
            LogicalOp::Or => choose(decided(), decided(), right),
            LogicalOp::Coalesce => {
                choose(operate(Operator::Nullish, [decided()]), right, decided())
            }
        };
        Some(bind(id, left, body))
    }

    /// The value of an expression that first checks whether a variable is initialized.
    fn checked(&mut self, local: u32, value: Option<&ir::Expr>) -> Option<Expr> {
        self.module.locals.guard(local)?;
        let value = match value {
            Some(value) => self.expr(value)?,
            None => Expr::Atom(Leaf::Undefined),
        };
        let id = self.temporary();
        Some(bind(id, value, self.access(local, Expr::Local(id))))
    }

    fn expr(&mut self, expr: &ir::Expr) -> Option<Expr> {
        if let Some((local, _, value)) = checked_local(expr) {
            return self.checked(local, value);
        }
        Some(match expr {
            ir::Expr::LocalGet(id) => self.read(*id),
            ir::Expr::LocalSet(id, value) => {
                let value = self.expr(value)?;
                self.assign(*id, value)
            }
            ir::Expr::Bool(b) => Expr::Atom(Leaf::Bit(*b)),
            ir::Expr::Number(n) => Expr::Atom(Leaf::Number(n.to_bits())),
            ir::Expr::Integer(n) => Expr::Atom(Leaf::Number((*n as f64).to_bits())),
            ir::Expr::String(text) => Expr::Atom(Leaf::Text(self.name(Name::Text(text.clone())))),
            ir::Expr::Null => Expr::Atom(Leaf::Null),
            ir::Expr::Undefined => Expr::Atom(Leaf::Undefined),
            ir::Expr::FuncRef(id) => Expr::Function(self.name(Name::Function(*id))),
            ir::Expr::Binary {
                op, left, right, ..
            } => {
                let operator = Operator::Named(self.name(Name::Operator(binary(*op))));
                operate(operator, [self.expr(left)?, self.expr(right)?])
            }
            ir::Expr::Compare {
                op, left, right, ..
            } => {
                let (left, right) = (self.expr(left)?, self.expr(right)?);
                self.compare(*op, left, right)
            }
            ir::Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => operate(Operator::Not, [self.expr(operand)?]),
            ir::Expr::Unary { op, operand } => {
                let operator = Operator::Named(self.name(Name::Operator(unary(*op))));
                operate(operator, [self.expr(operand)?])
            }
            ir::Expr::Logical {
                op, left, right, ..
            } => self.logical(*op, left, right)?,
            ir::Expr::Sequence(exprs) => {
                let (last, first) = exprs.split_last()?;
                let first = first
                    .iter()
                    .map(|e| self.expr(e))
                    .collect::<Option<Vec<_>>>()?;
                let last = self.expr(last)?;
                (first.into_iter().rev()).fold(last, |body, e| bind(self.temporary(), e, body))
            }
            ir::Expr::Call { callee, args, .. } => match runtime_call(callee, args) {
                Some(RuntimeCall::Throw(ErrorKind::ReferenceError, message)) => {
                    self.reference_error(message.into())
                }
                _ => self.call(callee, args)?,
            },
            ir::Expr::Closure {
                func_id,
                captures_this: false,
                captures_new_target: false,
                ..
            } => {
                let captures = &self.module.interfaces.get(func_id)?.captures;
                let operands = captures.iter().map(|&id| Expr::Local(id as usize));
                operate(
                    Operator::Closure(self.name(Name::Function(*func_id))),
                    operands,
                )
            }
            ir::Expr::Object(fields) => self.object(
                fields
                    .iter()
                    .map(|(key, value)| Some((key.as_str(), value))),
            )?,
            ir::Expr::ObjectSpread { parts } => {
                self.object(parts.iter().map(|part| match part {
                    ObjectPart::Define(key, value) => Some((key.as_str(), value)),
                    _ => None,
                }))?
            }
            ir::Expr::New {
                class_name,
                args,
                type_args,
                cap_args_appended: 0,
                ..
            } if type_args.is_empty() => {
                let class = (self.module.classes.iter()).find(|class| class.name == *class_name)?;
                let fields = literal(class)?;
                if fields.len() != args.len() {
                    return None;
                }
                self.object(fields.into_iter().zip(args).map(Some))?
            }
            ir::Expr::PropertyGet {
                object, property, ..
            } => operate(Operator::Get(self.data(property)?), [self.expr(object)?]),
            ir::Expr::PropertySet {
                object,
                property,
                value,
                ..
            } => self.set(object, property, value)?,
            ir::Expr::PutValueSet {
                target,
                key,
                value,
                receiver,
                ..
            } if same_place(target, receiver) => match &**key {
                ir::Expr::String(key) => self.set(target, key, value)?,
                _ => return None,
            },
            ir::Expr::ErrorNew(message, _) => {
                let error = Operator::Named(self.name(Name::Operator("new Error")));
                let message = match message {
                    Some(message) => self.expr(message)?,
                    None => Expr::Atom(Leaf::Undefined),
                };
                operate(error, [message])
            }
            ir::Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => choose(
                self.expr(condition)?,
                self.expr(then_expr)?,
                self.expr(else_expr)?,
            ),
            _ => return None,
        })
    }

    /// The statements up to the first that always leaves, then `end`.
    fn block(&mut self, body: &[Stmt], end: Block) -> Option<Block> {
        let leaves = |stmt: &Stmt| matches!(stmt, Stmt::Return(..) | Stmt::Throw(_));
        let reached = (body.iter().position(leaves)).map_or(body, |last| &body[..=last]);
        self.statements += reached.len();
        (self.statements <= LONGEST).then_some(())?;
        (reached.iter().rev()).try_fold(end, |rest, stmt| self.statement(stmt, rest))
    }

    fn statement(&mut self, stmt: &Stmt, rest: Block) -> Option<Block> {
        let rest = Box::new(rest);
        Some(match stmt {
            Stmt::Let { id, .. } if self.module.locals.repeated.contains(id) => return None,
            Stmt::Let { id, init, .. } => {
                let value = match init {
                    Some(init) => self.expr(init)?,
                    None => Expr::Atom(Leaf::Undefined),
                };
                let local = *id as usize;
                if self.module.locals.guarded.contains(id) {
                    let write = operate(Operator::Write, [Expr::Local(local), value]);
                    let initialize = operate(Operator::Initialize, [Expr::Local(local)]);
                    let rest = Box::new(Block::Evaluate(Box::new(initialize), rest));
                    Block::Evaluate(Box::new(write), rest)
                } else {
                    Block::Let(local, Box::new(self.stored(*id, value)), rest)
                }
            }
            Stmt::PreallocateTdzBoxes(ids) => ids.iter().rev().fold(*rest, |rest, &id| {
                let cell = self.cell(id, None);
                Block::Let(id as usize, Box::new(cell), Box::new(rest))
            }),
            Stmt::Expr(expr) => Block::Evaluate(Box::new(self.expr(expr)?), rest),
            Stmt::Return(value, _) => Block::Return(Box::new(match value {
                Some(value) => self.expr(value)?,
                None => Expr::Atom(Leaf::Undefined),
            })),
            Stmt::Throw(value) => {
                let value = Box::new(self.expr(value)?);
                Block::Evaluate(Box::new(Expr::Throw(value)), rest)
            }
            Stmt::If {
                condition,
                then_branch,
                else_branch,
            } => Block::If(
                Box::new(self.expr(condition)?),
                Box::new(self.block(then_branch, Block::End)?),
                Box::new(self.block(else_branch.as_deref().unwrap_or_default(), Block::End)?),
                rest,
            ),
            _ => return None,
        })
    }

    /// The initial value of a variable or a fresh cell that holds it.
    fn stored(&mut self, id: u32, value: Expr) -> Expr {
        if self.module.interfaces.cell(id) {
            self.cell(id, Some(value))
        } else {
            value
        }
    }

    fn body(&mut self, code: &Code<'_>) -> Option<Block> {
        if !code.synchronous || !code.params.iter().all(plain) {
            return None;
        }
        let end = Block::Return(Box::new(Expr::Atom(Leaf::Undefined)));
        let body = self.block(code.body, end)?;
        let cells = (code.params.iter()).filter(|p| self.module.interfaces.cell(p.id));
        Some(cells.rev().fold(body, |body, p| {
            let cell = self.stored(p.id, Expr::Local(p.id as usize));
            Block::Let(p.id as usize, Box::new(cell), Box::new(body))
        }))
    }
}

fn binary(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Div => "/",
        BinaryOp::Mod => "%",
        BinaryOp::Pow => "**",
        BinaryOp::BitAnd => "&",
        BinaryOp::BitOr => "|",
        BinaryOp::BitXor => "^",
        BinaryOp::Shl => "<<",
        BinaryOp::Shr => ">>",
        BinaryOp::UShr => ">>>",
    }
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
pub(super) fn extract(module: &Module<'_>, code: &Code<'_>, names: &mut Names) -> Hir {
    let symbol = names.insert_full(Name::Function(code.id)).0;
    let mut capture = Capture {
        module,
        names,
        temporaries: 0,
        statements: 0,
        cells: Vec::new(),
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
