//! Translate one function body, preserving evaluation order.
use super::super::data::Handler;
use super::*;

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

impl<'a> Capture<'a> {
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
    pub(super) fn temporary(&mut self) -> usize {
        self.temporaries += 1;
        u32::MAX as usize + self.temporaries
    }

    fn read(&mut self, id: u32) -> Expr {
        let value = self.load(id);
        self.access(id, value)
    }

    /// The value of a variable that is initialized.
    fn load(&mut self, id: u32) -> Expr {
        let local = Expr::Local(id as usize);
        match self.module.globals.get(&id) {
            Some(Global::Function { id: f, .. }) => Expr::Function(self.name(Name::Function(*f))),
            Some(Global::Closure(f)) => {
                operate(Operator::Closure(self.name(Name::Function(*f))), [])
            }
            Some(Global::Variable) => operate(Operator::Get(self.name(Name::Variable(id))), []),
            None if self.module.interfaces.cell(id) => operate(Operator::Read, [local]),
            None => local,
        }
    }

    /// Access a variable once it is initialized.
    fn access(&mut self, id: u32, access: Expr) -> Expr {
        let local = !self.module.globals.contains_key(&id);
        match self.module.locals.guard(id).filter(|_| local) {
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
        let written = self.temporary();
        let save = self.save(id, Expr::Local(written));
        bind(written, value, self.access(id, save))
    }

    /// Write a variable that is initialized.
    fn save(&mut self, id: u32, value: Expr) -> Expr {
        match self.module.globals.get(&id) {
            // The variable already holds this function.
            Some(Global::Function { .. } | Global::Closure(_)) => value,
            Some(Global::Variable) => {
                let set = Operator::Set(self.name(Name::Variable(id)));
                self.store(value, |value| operate(set, [value]))
            }
            None if self.module.interfaces.cell(id) => {
                let cell = Expr::Local(id as usize);
                self.store(value, |value| operate(Operator::Write, [cell, value]))
            }
            None => Expr::Assign(id as usize, Box::new(value)),
        }
    }

    /// An assignment results in the value that it writes.
    fn store(&mut self, value: Expr, write: impl FnOnce(Expr) -> Expr) -> Expr {
        let written = self.temporary();
        let write = write(Expr::Local(written));
        let result = bind(self.temporary(), write, Expr::Local(written));
        bind(written, value, result)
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

    fn arguments(&mut self, callee: &ir::Expr, args: &[ir::Expr]) -> Option<Box<Fields>> {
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
        Some(row(operands.into_iter().enumerate()))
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

    /// `++` or `--`. The value of a postfix update is the old number. A variable that was read
    /// is initialized.
    fn update(&mut self, id: u32, op: UpdateOp, prefix: bool) -> Expr {
        let old = operate(Operator::ToNumber, [self.load(id)]);
        let step = binary(match op {
            UpdateOp::Increment => BinaryOp::Add,
            UpdateOp::Decrement => BinaryOp::Sub,
        });
        let step = Operator::Named(self.name(Name::Operator(step)));
        let one = Expr::Atom(Leaf::Number(1f64.to_bits()));
        let update = if prefix {
            self.save(id, operate(step, [old, one]))
        } else {
            let number = self.temporary();
            let write = self.save(id, operate(step, [Expr::Local(number), one]));
            let result = bind(self.temporary(), write, Expr::Local(number));
            bind(number, old, result)
        };
        self.access(id, update)
    }

    pub(super) fn expr(&mut self, expr: &ir::Expr) -> Option<Expr> {
        if let Some((local, _, value)) = checked_local(expr) {
            return self.checked(local, value);
        }
        Some(match expr {
            ir::Expr::LocalGet(id) => self.read(*id),
            ir::Expr::LocalSet(id, value) => {
                let value = self.expr(value)?;
                self.assign(*id, value)
            }
            ir::Expr::Update { id, op, prefix } => self.update(*id, *op, *prefix),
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
                _ => Expr::Invoke(self.arguments(callee, args)?, None),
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
    pub(super) fn block(&mut self, body: &'a [Stmt], end: Block) -> Option<Block> {
        let leaves = |stmt: &Stmt| {
            matches!(
                stmt,
                Stmt::Return(..)
                    | Stmt::Throw(_)
                    | Stmt::Break
                    | Stmt::Continue
                    | Stmt::LabeledBreak(_)
                    | Stmt::LabeledContinue(_)
            )
        };
        let reached = (body.iter().position(leaves)).map_or(body, |last| &body[..=last]);
        self.statements += reached.len();
        (self.statements <= LONGEST).then_some(())?;
        (reached.iter().rev()).try_fold(end, |rest, stmt| self.statement(stmt, rest))
    }

    // Only the call can throw in this protected expression. In particular a guarded
    // read of an argument would require a handler around argument evaluation too.
    fn protected(&mut self, body: &[Stmt], catch: &ir::CatchClause) -> Option<Expr> {
        let [Stmt::Return(Some(ir::Expr::Call { callee, args, .. }), _)] = body else {
            return None;
        };
        let [Stmt::Return(Some(result), _)] = catch.body.as_slice() else {
            return None;
        };
        if !matches!(**callee, ir::Expr::FuncRef(_)) || runtime_call(callee, args).is_some() {
            return None;
        }
        let plain = |arg: &ir::Expr| match arg {
            ir::Expr::LocalGet(id) => !self.module.locals.guarded.contains(id),
            ir::Expr::Bool(_)
            | ir::Expr::Number(_)
            | ir::Expr::Integer(_)
            | ir::Expr::String(_)
            | ir::Expr::Null
            | ir::Expr::Undefined => true,
            _ => false,
        };
        args.iter().all(plain).then_some(())?;
        let binding = match &catch.param {
            Some((id, _)) if !self.module.interfaces.cell(*id) => *id as usize,
            Some(_) => return None,
            None => self.temporary(),
        };
        let args = self.arguments(callee, args)?;
        let handler = Handler {
            binding,
            body: Box::new(self.expr(result)?),
        };
        Some(Expr::Invoke(args, Some(Box::new(handler))))
    }

    fn statement(&mut self, stmt: &'a Stmt, rest: Block) -> Option<Block> {
        let rest = Box::new(rest);
        Some(match stmt {
            Stmt::Let { id, init, .. } if self.hoisted.contains(id) => match init {
                Some(init) => {
                    let value = self.expr(init)?;
                    Block::Evaluate(Box::new(self.assign(*id, value)), rest)
                }
                None => *rest,
            },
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
            Stmt::Try {
                body,
                catch: Some(catch),
                finally: None,
                ..
            } => Block::Return(Box::new(self.protected(body, catch)?)),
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
            Stmt::While { .. } | Stmt::DoWhile { .. } | Stmt::For { .. } | Stmt::Labeled { .. } => {
                self.labeled(Vec::new(), stmt, *rest)?
            }
            stmt => self.jump(stmt)?,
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

    /// The function starts with the declarations of its `var` variables. Another declaration
    /// of one assigns it.
    fn hoisted(&mut self, body: &'a [Stmt], end: Block) -> Option<Block> {
        let (boxes, body) = match body {
            [Stmt::PreallocateBoxes(ids), body @ ..] => (ids.as_slice(), body),
            body => (&[][..], body),
        };
        let hoisted = body.iter().map_while(|stmt| match stmt {
            Stmt::Let {
                id,
                init: Some(ir::Expr::Undefined),
                lexical: false,
                ..
            } => Some(*id),
            _ => None,
        });
        let count = hoisted.clone().count();
        self.hoisted = hoisted.collect();
        (boxes.iter().all(|id| self.hoisted.contains(id))).then_some(())?;
        let body = self.block(&body[count..], end)?;
        let hoisted = std::mem::take(&mut self.hoisted);
        Some(hoisted.into_iter().fold(body, |body, id| {
            let value = self.stored(id, Expr::Atom(Leaf::Undefined));
            Block::Let(id as usize, Box::new(value), Box::new(body))
        }))
    }

    pub(super) fn body(&mut self, code: &Code<'a>) -> Option<Block> {
        if !code.synchronous || !code.params.iter().all(plain) {
            return None;
        }
        let end = Block::Return(Box::new(Expr::Atom(Leaf::Undefined)));
        let body = self.hoisted(code.body, end)?;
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
