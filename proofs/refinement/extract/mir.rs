use super::{
    Lowered, Name, Names,
    data::{
        Answer, Argument, Edge, Facts, Held, Kind, Leaf, Linkage, Mir, MirOp, Operand, Operator,
        Relation, Slot,
    },
    hir::{Interfaces, Origin, unary},
};
use indexmap::{IndexMap, IndexSet};
use perry_hir::ir::UnaryOp;
use perry_input::services::Runtime;
use perry_mir::{
    Absence, Absent, AllocOp, BinaryKind, BinaryOp, BrOp, CallOp, CompareKind, CompareOp, CondBrOp,
    ErrorKind, ErrorNewOp, FieldGetOp, FieldSetOp, GlobalLoadOp, GlobalOp, IsAbsentOp, JsonBoxOp,
    NegateOp, NeverType, NotOp, RaiseOp, RecordKind, RecordType, RethrowOp, ReturnOp,
    SignatureType, SlotType, StoreOp, StringConstOp, TruthyOp, WrapOp, absence, present_type,
    stored_absence,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        op_interfaces::OneRegionInterface,
        ops::{ConstantOp, FuncOp},
        types::{IntegerType, Signedness},
    },
    context::{Context, Ptr},
    linked_list::{ContainsLinkedList, LinkedList},
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_control::schema::ResultType;
use std::collections::{HashMap, HashSet};

/// A captured definition: a value of the function or a step that spells one of its operations.
#[derive(PartialEq, Eq, Hash)]
enum Definition {
    Value(Value),
    Step(usize),
}

/// An operand with the name of its slot and what its type tells.
struct Input {
    slot: Slot,
    kind: Option<Kind>,
}

/// Where the variables that the source captures are in MIR, by their position in the source.
struct Environment {
    /// The position that each slot of the environment record holds, unless it is unused.
    slots: Vec<Option<usize>>,
    /// Capture-free functions without a slot.
    functions: Vec<(usize, u32)>,
}

/// What the types of one operation tell.
struct Performed {
    operands: Vec<Operand>,
    kind: Option<Kind>,
}

struct Capture<'a> {
    ctx: &'a Context,
    lowered: &'a Lowered,
    interfaces: &'a Interfaces,
    names: &'a mut Names,
    blocks: IndexSet<Ptr<BasicBlock>>,
    values: IndexSet<Definition>,
    performed: IndexMap<Operator, Vec<Performed>>,
    /// The record types.
    layouts: IndexSet<TypeHandle>,
    /// The function that the target omits as its result.
    result: Option<u32>,
    body: Vec<MirOp>,
}

fn bit(ctx: &Context, ty: TypeHandle) -> bool {
    (ty.deref(ctx).downcast_ref::<IntegerType>())
        .is_some_and(|i| i.width() == 1 && i.signedness() == Signedness::Signless)
}

fn record<R>(ctx: &Context, ty: TypeHandle, read: impl FnOnce(&RecordType) -> R) -> Option<R> {
    ty.deref(ctx).downcast_ref::<RecordType>().map(read)
}

fn pair<A, B>(a: Vec<A>, b: Vec<B>) -> Option<impl Iterator<Item = (A, B)>> {
    (a.len() == b.len()).then(|| a.into_iter().zip(b))
}

/// Whether a value of this type is a source value and no machine integer or address.
fn readable(ctx: &Context, ty: TypeHandle) -> bool {
    let t = ty.deref(ctx);
    bit(ctx, ty) || !t.is::<IntegerType>() && !t.is::<SlotType>()
}

impl Capture<'_> {
    fn name(&mut self, name: Name) -> usize {
        self.names.insert_full(name).0
    }

    fn property(&mut self, key: &str) -> usize {
        self.name(Name::Property(key.to_owned()))
    }

    fn function(&mut self, id: u32) -> usize {
        self.name(Name::Function(id))
    }

    fn operator(&mut self, name: &'static str) -> Operator {
        Operator::Named(self.name(Name::Operator(name)))
    }

    fn id(&mut self, value: Value) -> usize {
        self.values.insert_full(Definition::Value(value)).0
    }

    fn step(&mut self) -> usize {
        let id = self.values.len();
        self.values.insert(Definition::Step(id));
        id
    }

    fn atom(&mut self, leaf: Leaf) -> usize {
        let id = self.step();
        self.body.push(MirOp::Atom(id, leaf));
        id
    }

    fn row(&mut self, slots: Vec<Slot>) -> usize {
        let id = self.step();
        self.body.push(MirOp::Row(id, slots));
        id
    }

    fn operate(&mut self, result: usize, operator: Operator, slots: Vec<Slot>) {
        let row = self.row(slots);
        self.body.push(MirOp::Operate(result, operator, row));
    }

    fn input(&mut self, name: usize, value: Value) -> Input {
        Input {
            slot: Slot {
                name,
                value: self.id(value),
            },
            kind: self.kind(value.get_type(self.ctx)),
        }
    }

    fn inputs(&mut self, operands: &[Value]) -> Vec<Input> {
        let operands = operands.iter().enumerate();
        operands
            .map(|(name, &value)| self.input(name, value))
            .collect()
    }

    /// An operation whose result has a type.
    fn perform(
        &mut self,
        result: usize,
        operator: Operator,
        inputs: Vec<Input>,
        kind: Option<Kind>,
    ) {
        let operand = |input: &Input| {
            Some(Operand {
                name: input.slot.name,
                kind: input.kind?,
            })
        };
        let operands = inputs.iter().filter_map(operand).collect();
        let performed = self.performed.entry(operator).or_default();
        performed.push(Performed { operands, kind });
        self.operate(
            result,
            operator,
            inputs.into_iter().map(|input| input.slot).collect(),
        );
    }

    fn create(&mut self, result: usize, inputs: Vec<Input>, kind: Option<Kind>) {
        let shape = inputs.iter().map(|input| input.slot.name).collect();
        let new = Operator::New(self.name(Name::Object(shape)));
        self.perform(result, new, inputs, kind);
    }

    /// Pass the operands to an operation by position.
    fn positional(&mut self, result: usize, operator: Operator, operands: &[usize]) {
        let slots = operands.iter().enumerate();
        let slots = slots.map(|(name, &value)| Slot { name, value }).collect();
        self.operate(result, operator, slots);
    }

    /// The closure that a callable value of this type can be.
    fn closure(&self, ty: TypeHandle) -> Option<&crate::Closure> {
        let environment = record(self.ctx, ty, |r| {
            let fields = r.fields().ok()?;
            let [(_, environment)] = fields else {
                return None;
            };
            (r.kind() == RecordKind::Callable).then_some(*environment)
        })??;
        self.lowered.closures.get(&environment)
    }

    fn kind(&mut self, ty: TypeHandle) -> Option<Kind> {
        use SignatureType::{BigInt, Number, String};
        let ctx = self.ctx;
        if bit(ctx, ty) {
            return Some(Kind::Boolean);
        }
        if let Some(absence) = absence(ctx, ty) {
            return match absence {
                _ if !present_type(ctx, ty).deref(ctx).is::<NeverType>() => None,
                Absence::Null => Some(Kind::Null),
                Absence::Undefined => Some(Kind::Undefined),
                Absence::Both => None,
            };
        }
        if let Some(closure) = self.closure(ty) {
            return if self.interfaces.get(&closure.id)?.captures.is_empty() {
                self.bare(closure.id)
            } else {
                Some(Kind::Function(self.function(closure.id)))
            };
        }
        if record(ctx, ty, |r| r.kind() == RecordKind::Object) == Some(true) {
            return Some(Kind::Record(self.layouts.insert_full(ty).0));
        }
        [
            (Number, Kind::Number),
            (String, Kind::Text),
            (BigInt, Kind::BigInt),
        ]
        .into_iter()
        .find_map(|(signature, kind)| signature.matches(ctx, ty).then_some(kind))
    }

    /// The type of a slot tells what reading its property results in. MIR omits a module
    /// variable that can only hold one capture-free function.
    fn reads(&mut self) -> Vec<Answer> {
        let (mut answers, mut layout) = (Vec::new(), 0);
        for (&variable, &function) in &self.lowered.functions {
            let variable = self.names.get_index_of(&Name::Variable(variable));
            if let (Some(variable), Some(kind)) = (variable, self.bare(function)) {
                answers.push(Answer {
                    operator: Operator::Get(variable),
                    operands: Vec::new(),
                    kind,
                });
            }
        }
        while let Some(&ty) = self.layouts.get_index(layout) {
            let receiver = Operand {
                name: 0,
                kind: Kind::Record(layout),
            };
            let fields = record(self.ctx, ty, |r| r.fields().map(<[_]>::to_vec));
            for (key, slot) in fields.into_iter().flatten().flatten() {
                let property = self.names.get_index_of(&Name::Property(key));
                if let (Some(property), Some(kind)) = (property, self.kind(slot)) {
                    answers.push(Answer {
                        operator: Operator::Get(property),
                        operands: vec![receiver],
                        kind,
                    });
                }
            }
            layout += 1;
        }
        answers
    }

    fn environment(&self, closure: &crate::Closure) -> Option<Environment> {
        let source = &self.interfaces.get(&closure.id)?.captures;
        let position = |id: &u32| source.iter().position(|other| other == id);
        let slots: Vec<_> = (closure.captures.iter())
            .map(|captured| match captured {
                Some(id) => position(id).map(Some),
                None => Some(None),
            })
            .collect::<Option<_>>()?;
        let functions: Vec<_> = (closure.functions.iter())
            .filter(|(id, _)| !self.interfaces.cell(**id))
            .map(|(id, &function)| Some((position(id)?, function)))
            .collect::<Option<_>>()?;
        let held = slots.iter().flatten().count();
        (held + functions.len() == source.len()).then_some(Environment { slots, functions })
    }

    /// Operands in insertion order. An omitted property is absent from the object.
    fn fields(
        &mut self,
        op: Ptr<Operation>,
        alloc: &AllocOp,
        ty: TypeHandle,
    ) -> Option<Vec<Input>> {
        let ctx = self.ctx;
        let names: Vec<_> = record(ctx, ty, |r| {
            let fields = r.fields().ok()?;
            Some(fields.iter().map(|(name, _)| name.clone()).collect())
        })??;
        let operands: Vec<_> = op.deref(ctx).operands().collect();
        let order: Vec<usize> = match alloc.get_attr_perry_field_order(ctx) {
            Some(order) => order.0.iter().map(|&i| i as usize).collect(),
            None if names.len() <= 1 => (0..names.len()).collect(),
            None => return None,
        };
        let omitted = |value: &Value| {
            let origin = value.defining_op();
            origin.is_some_and(|op| stored_absence(ctx, op) == Some(Absent::Omitted))
        };
        let mut remaining: HashMap<_, _> = pair(names, operands)?.enumerate().collect();
        let mut inputs = Vec::new();
        for slot in order {
            let (name, operand) = remaining.remove(&slot)?;
            if !omitted(&operand) {
                let property = self.property(&name);
                inputs.push(self.input(property, operand));
            }
        }
        let mut unnamed = remaining.values();
        unnamed
            .all(|(_, operand)| omitted(operand))
            .then_some(inputs)
    }

    fn allocate(&mut self, op: Ptr<Operation>, alloc: &AllocOp, result: Value) -> Option<()> {
        let ctx = self.ctx;
        let ty = result.get_type(ctx);
        let id = self.id(result);
        if let Some(closure) = self.lowered.closures.get(&ty) {
            let environment = self.environment(closure)?;
            let operands: Vec<_> = op.deref(ctx).operands().collect();
            let mut slots = Vec::new();
            for (name, value) in pair(environment.slots, operands)? {
                let value = self.id(value);
                slots.extend(name.map(|name| Slot { name, value }));
            }
            for (name, function) in environment.functions {
                let (value, _) = self.function_value(function)?;
                slots.push(Slot { name, value });
            }
            // A function expects the captured variables in source order.
            slots.sort_by_key(|slot| slot.name);
            self.body.push(MirOp::Row(id, slots));
            return Some(());
        }
        if let Some(closure) = self.closure(ty) {
            let create = Operator::Closure(self.function(closure.id));
            let environment = self.id(op.deref(ctx).get_operand(0));
            self.body.push(MirOp::Operate(id, create, environment));
            return Some(());
        }
        (record(ctx, ty, |r| r.kind()) == Some(RecordKind::Object)).then_some(())?;
        let inputs = self.fields(op, alloc, ty)?;
        let kind = self.kind(ty);
        self.create(id, inputs, kind);
        Some(())
    }

    fn read(&mut self, get: &FieldGetOp, receiver: Value, result: Value) -> Option<()> {
        let ctx = self.ctx;
        let (ty, field) = (receiver.get_type(ctx), get.get_attr_perry_get_field(ctx)?);
        let (id, from) = (self.id(result), self.id(receiver));
        if self.closure(ty).is_some() {
            self.body.push(MirOp::Environment(id, from));
            return Some(());
        }
        if let Some(closure) = self.lowered.closures.get(&ty) {
            let slot = record(ctx, ty, |r| {
                let fields = r.fields().ok()?;
                fields.iter().position(|(name, _)| *name == field.as_str())
            })??;
            let name = (*self.environment(closure)?.slots.get(slot)?)?;
            self.body.push(MirOp::Project(id, from, name));
            return Some(());
        }
        (record(ctx, ty, |r| r.kind()) == Some(RecordKind::Object)).then_some(())?;
        let get = Operator::Get(self.property(field.as_str()));
        self.positional(id, get, &[from]);
        Some(())
    }

    /// The source variable that a module cell holds.
    fn variable(&mut self, slot: Value) -> Option<usize> {
        let name = GlobalOp::of(self.ctx, slot)?.get_attr_perry_global(self.ctx)?;
        let name: &str = name.as_ref().as_ref();
        let id = name.strip_prefix("global_")?.parse().ok()?;
        Some(self.name(Name::Variable(id)))
    }

    /// The text that a value holds.
    fn text(&self, value: Value) -> Option<String> {
        let op = value.defining_op()?;
        if Operation::is_op::<JsonBoxOp>(op, self.ctx) {
            return self.text(op.deref(self.ctx).get_operand(0));
        }
        let text = Operation::get_op::<StringConstOp>(op, self.ctx)?;
        Some(
            text.get_attr_perry_string_value(self.ctx)?
                .as_str()
                .to_owned(),
        )
    }

    /// The kind of a function that captures nothing.
    fn bare(&mut self, id: u32) -> Option<Kind> {
        let code = self.function(id);
        let identity = match self.interfaces.get(&id)?.origin {
            Origin::Closure => Leaf::Anonymous,
            Origin::Declared | Origin::Operation(_) => Leaf::Function(code),
        };
        Some(Kind::Bare(code, identity))
    }

    fn function_value(&mut self, id: u32) -> Option<(usize, Kind)> {
        let code = self.function(id);
        let value = self.step();
        if self.interfaces.get(&id)?.origin == Origin::Closure {
            let environment = self.row(Vec::new());
            (self.body).push(MirOp::Operate(value, Operator::Closure(code), environment));
        } else {
            self.body.push(MirOp::Function(value, code));
        }
        Some((value, self.bare(id)?))
    }

    fn operation(&mut self, operation: Runtime, result: Value, operands: &[Value]) -> Option<()> {
        let (operator, operands) = match (operation, operands) {
            (Runtime::LooseEqual, &[a, b]) => (self.operator("=="), vec![a, b]),
            (Runtime::OrdinaryGet, &[object, key, receiver]) if object == receiver => {
                let key = self.text(key)?;
                (Operator::Get(self.property(&key)), vec![object])
            }
            (Runtime::AssignProperty | Runtime::AssignIndexedProperty, &[object, key, value]) => {
                let key = self.text(key)?;
                (Operator::Set(self.property(&key)), vec![object, value])
            }
            _ => return None,
        };
        let (result, inputs) = (self.id(result), self.inputs(&operands));
        self.perform(result, operator, inputs, None);
        Some(())
    }

    fn call(&mut self, call: &CallOp, result: Option<Value>, operands: &[Value]) -> Option<()> {
        use crate::Argument::{Environment, Parameter};
        let ctx = self.ctx;
        let symbol = call.get_attr_perry_callee(ctx)?;
        let declaration = self.lowered.declarations.get(symbol.as_ref())?;
        (operands.len() == declaration.arguments.len()).then_some(())?;
        let interface = self.interfaces.get(&declaration.id)?;
        let held = |wanted: crate::Argument| {
            let held = (declaration.arguments.iter()).position(|argument| *argument == wanted);
            operands.get(held?).copied()
        };
        let reads = interface.reads.as_ref()?;
        if let Origin::Operation(operation) = interface.origin {
            let operands = (0..reads.len()).map(|position| held(Parameter(position)));
            return self.operation(operation, result?, &operands.collect::<Option<Vec<_>>>()?);
        }
        let environment = match held(Environment) {
            Some(environment) => self.id(environment),
            None => self.row(Vec::new()),
        };
        let mut inputs = vec![Input {
            slot: Slot {
                name: 0,
                value: environment,
            },
            kind: None,
        }];
        for (position, _) in reads.iter().enumerate().filter(|(_, read)| **read) {
            inputs.push(match declaration.functions.get(&position) {
                Some(function) => {
                    let (value, kind) = self.function_value(*function)?;
                    let slot = Slot {
                        name: position + 1,
                        value,
                    };
                    Input {
                        slot,
                        kind: Some(kind),
                    }
                }
                None => self.input(position + 1, held(Parameter(position))?),
            });
        }
        let (result, kind) = match result {
            Some(result) => (self.id(result), self.kind(result.get_type(ctx))),
            None => {
                let kind = match declaration.result {
                    Some(function) => self.bare(function),
                    None => Some(Kind::Undefined),
                };
                (self.step(), kind)
            }
        };
        let operator = Operator::Call(self.function(declaration.id));
        self.perform(result, operator, inputs, kind);
        Some(())
    }

    fn compare(&mut self, compare: &CompareOp, result: usize, operands: &[usize]) -> Option<()> {
        let operator = match *compare.get_attr_perry_compare_kind(self.ctx)? {
            CompareKind::Eq => Operator::Equal,
            CompareKind::Ne => {
                let equal = self.step();
                self.positional(equal, Operator::Equal, operands);
                self.positional(result, Operator::Not, &[equal]);
                return Some(());
            }
            CompareKind::Lt => Operator::Compare(Relation::Less),
            CompareKind::Le => Operator::Compare(Relation::LessEqual),
            CompareKind::Gt => Operator::Compare(Relation::Greater),
            CompareKind::Ge => Operator::Compare(Relation::GreaterEqual),
        };
        self.positional(result, operator, operands);
        Some(())
    }

    /// An operation that computes one value from its operands.
    fn compute(&mut self, op: Ptr<Operation>, result: Value, operands: &[Value]) -> Option<()> {
        let ctx = self.ctx;
        let id = self.id(result);
        if let Some(constant) = Operation::get_op::<ConstantOp>(op, ctx) {
            let attr = constant.get_attr_builtin_constant_value(ctx)?;
            let leaf = if let Some(n) = attr.downcast_ref::<FPDoubleAttr>() {
                Leaf::Number(f64::from(n.clone()).to_bits())
            } else {
                Leaf::Bit(!attr.downcast_ref::<IntegerAttr>()?.value().is_zero())
            };
            self.body.push(MirOp::Atom(id, leaf));
            return Some(());
        }
        if let Some(text) = Operation::get_op::<StringConstOp>(op, ctx) {
            let text = text.get_attr_perry_string_value(ctx)?.as_str().to_owned();
            let text = Leaf::Text(self.name(Name::Text(text)));
            self.body.push(MirOp::Atom(id, text));
            return Some(());
        }
        if let Some(absent) = stored_absence(ctx, op) {
            self.body.push(match absent {
                Absent::Null => MirOp::Atom(id, Leaf::Null),
                Absent::Undefined => MirOp::Atom(id, Leaf::Undefined),
                // Only an allocation can use it.
                Absent::Omitted => return Some(()),
            });
            return Some(());
        }
        if perry_mir::intrinsic_of(ctx, op) == Some(perry_mir::Intrinsic::JsonObject) {
            let kind = self.kind(result.get_type(ctx));
            self.create(id, Vec::new(), kind);
            return Some(());
        }
        if let Some(alloc) = Operation::get_op::<AllocOp>(op, ctx) {
            return self.allocate(op, &alloc, result);
        }
        let &first = operands.first()?;
        if let Some(get) = Operation::get_op::<FieldGetOp>(op, ctx) {
            return self.read(&get, first, result);
        }
        if Operation::is_op::<GlobalLoadOp>(op, ctx) {
            let get = Operator::Get(self.variable(first)?);
            let kind = self.kind(result.get_type(ctx));
            self.perform(id, get, Vec::new(), kind);
            return Some(());
        }
        let values = operands;
        let operands: Vec<_> = operands.iter().map(|&v| self.id(v)).collect();
        if Operation::is_op::<JsonBoxOp>(op, ctx) || Operation::is_op::<WrapOp>(op, ctx) {
            let from = self.id(first);
            self.body.push(MirOp::Copy(id, from));
            return Some(());
        }
        if let Some(compare) = Operation::get_op::<CompareOp>(op, ctx) {
            return self.compare(&compare, id, &operands);
        }
        if let Some(test) = Operation::get_op::<IsAbsentOp>(op, ctx) {
            let absent = match *test.get_attr_perry_absence(ctx)? {
                Absence::Null => self.atom(Leaf::Null),
                Absence::Undefined => self.atom(Leaf::Undefined),
                Absence::Both => {
                    self.positional(id, Operator::Nullish, &operands);
                    return Some(());
                }
            };
            let value = self.id(first);
            self.positional(id, Operator::Equal, &[value, absent]);
            return Some(());
        }
        let operator = if let Some(binary) = Operation::get_op::<BinaryOp>(op, ctx) {
            self.operator(match *binary.get_attr_perry_binary_kind(ctx)? {
                BinaryKind::Add => "+",
                BinaryKind::Sub => "-",
                BinaryKind::Mul => "*",
                BinaryKind::Div => "/",
                BinaryKind::Rem => "%",
                _ => return None,
            })
        } else if Operation::is_op::<NegateOp>(op, ctx) {
            self.operator(unary(UnaryOp::Neg))
        } else if let Some(error) = Operation::get_op::<ErrorNewOp>(op, ctx) {
            (*error.get_attr_perry_error_kind(ctx)? == ErrorKind::Any).then_some(())?;
            self.operator("new Error")
        } else if Operation::is_op::<TruthyOp>(op, ctx) {
            Operator::Truthy
        } else if Operation::is_op::<NotOp>(op, ctx) {
            Operator::Not
        } else {
            return None;
        };
        let (inputs, kind) = (self.inputs(values), self.kind(result.get_type(ctx)));
        self.perform(id, operator, inputs, kind);
        Some(())
    }

    /// The edges to the successors of a terminator.
    fn edges(&mut self, op: Ptr<Operation>, operands: &[Value]) -> Option<Vec<Edge>> {
        let successors: Vec<_> = op.deref(self.ctx).successors().collect();
        let mut passed = operands.iter();
        let mut edges = Vec::new();
        for block in successors {
            let params = block.deref(self.ctx).get_num_arguments();
            let args = passed
                .by_ref()
                .take(params)
                .map(|&v| self.id(v))
                .collect::<Vec<_>>();
            (args.len() == params).then_some(())?;
            edges.push(Edge {
                label: self.blocks.get_index_of(&block)?,
                args,
            });
        }
        passed.next().is_none().then_some(edges)
    }

    fn effect(&mut self, op: Ptr<Operation>, operands: &[Value]) -> Option<()> {
        let ctx = self.ctx;
        if let Some(set) = Operation::get_op::<FieldSetOp>(op, ctx) {
            let [receiver, value] = *operands else {
                return None;
            };
            let object = record(ctx, receiver.get_type(ctx), |r| r.kind());
            (object == Some(RecordKind::Object)).then_some(())?;
            let field = set.get_attr_perry_set_field(ctx)?;
            let set = Operator::Set(self.property(field.as_str()));
            let (result, operands) = (self.step(), [self.id(receiver), self.id(value)]);
            self.positional(result, set, &operands);
            return Some(());
        }
        if Operation::is_op::<StoreOp>(op, ctx) {
            let &[cell, value] = operands else {
                return None;
            };
            let set = Operator::Set(self.variable(cell)?);
            let (result, value) = (self.step(), self.id(value));
            self.positional(result, set, &[value]);
            return Some(());
        }
        if Operation::is_op::<CondBrOp>(op, ctx) {
            let (test, passed) = operands.split_first()?;
            let test = self.id(*test);
            let edges: [Edge; 2] = self.edges(op, passed)?.try_into().ok()?;
            let [then, other] = edges;
            self.body.push(MirOp::CondBr(test, then, other));
            return Some(());
        }
        if Operation::is_op::<BrOp>(op, ctx) {
            let [edge]: [Edge; 1] = self.edges(op, operands)?.try_into().ok()?;
            self.body.push(MirOp::Br(edge));
            return Some(());
        }
        if Operation::is_op::<ReturnOp>(op, ctx) {
            let value = match operands {
                [] => match self.result {
                    Some(function) => self.function_value(function)?.0,
                    None => self.atom(Leaf::Undefined),
                },
                [value] => self.id(*value),
                _ => return None,
            };
            self.body.push(MirOp::Return(value));
            return Some(());
        }
        if Operation::is_op::<RethrowOp>(op, ctx) {
            let raise = operands.first()?.defining_op()?;
            Operation::is_op::<RaiseOp>(raise, ctx).then_some(())?;
            let thrown = raise.deref(ctx).get_operand(0);
            let thrown = self.id(thrown);
            self.body.push(MirOp::Throw(thrown));
            return Some(());
        }
        None
    }

    fn parameter(&mut self, value: Value) -> Option<usize> {
        readable(self.ctx, value.get_type(self.ctx)).then(|| self.id(value))
    }

    /// What each argument holds, and what is known about the inputs of the source.
    fn entry(
        &mut self,
        f: &FuncOp,
        linkage: Linkage,
    ) -> Option<(Vec<Argument>, Vec<Option<Kind>>)> {
        let ctx = self.ctx;
        let declaration = self.lowered.declaration(f)?;
        let interface = self.interfaces.get(&declaration.id)?;
        let captures = interface.captures.len();
        let mut facts = vec![None; captures + interface.reads.as_ref()?.len()];
        for (&position, &function) in &declaration.functions {
            *facts.get_mut(captures + position)? = self.bare(function);
        }
        let values: Vec<_> = self.blocks.first()?.deref(ctx).arguments().collect();
        (values.len() == declaration.arguments.len()).then_some(())?;
        let mut args = Vec::new();
        for (argument, value) in declaration.arguments.iter().zip(values) {
            let ty = value.get_type(ctx);
            // Nothing can call this specialization.
            if ty.deref(ctx).is::<NeverType>() {
                return None;
            }
            let id = self.parameter(value)?;
            let held = match *argument {
                crate::Argument::Environment => {
                    let environment = self.environment(self.lowered.closures.get(&ty)?)?;
                    let fields = record(ctx, ty, |r| r.fields().map(<[_]>::to_vec))?.ok()?;
                    for (position, (_, slot)) in pair(environment.slots, fields)? {
                        if let Some(position) = position {
                            *facts.get_mut(position)? = self.kind(slot);
                        }
                    }
                    for (position, function) in environment.functions {
                        *facts.get_mut(position)? = self.bare(function);
                    }
                    Held::Environment
                }
                crate::Argument::Parameter(position) => {
                    *facts.get_mut(captures + position)? = self.kind(ty);
                    Held::Parameter(position)
                }
            };
            args.push(Argument { id, held });
        }
        // The host knows only the signature in the source.
        let facts = match linkage {
            Linkage::Export => interface.converted.clone(),
            Linkage::Internal => facts,
        };
        Some((args, facts))
    }

    fn symbol(&mut self, f: &FuncOp, linkage: Linkage) -> Option<usize> {
        let name = match linkage {
            Linkage::Internal => Name::Function(self.lowered.declaration(f)?.id),
            Linkage::Export => match perry_mir::export_names(self.ctx, f).as_slice() {
                [name] => Name::Export(name.as_str().to_owned()),
                _ => return None,
            },
        };
        Some(self.name(name))
    }

    fn function_body(
        &mut self,
        f: &FuncOp,
        linkage: Linkage,
    ) -> Option<(Vec<Argument>, Vec<Option<Kind>>)> {
        let ctx = self.ctx;
        (!perry_mir::is_async(ctx, f)).then_some(())?;
        let entry = self.entry(f, linkage)?;
        let mut order = Vec::new();
        postorder(ctx, *self.blocks.first()?, &mut IndexSet::new(), &mut order);
        for block in order.into_iter().rev() {
            let label = self.blocks.get_index_of(&block)?;
            let b = block.deref(ctx);
            if label != 0 {
                let params = b
                    .arguments()
                    .map(|v| self.parameter(v))
                    .collect::<Option<_>>()?;
                self.body.push(MirOp::Block(label, params));
            }
            for op in b.iter(ctx) {
                self.instruction(op)?;
            }
        }
        Some(entry)
    }

    /// The next instruction must throw the exception that this one makes pending.
    fn raise(&self, raise: Ptr<Operation>) -> Option<()> {
        let ctx = self.ctx;
        let raise = raise.deref(ctx);
        let (thrown, status) = (raise.get_operand(0), raise.get_result(0));
        let next = raise.get_next()?;
        let throws = Operation::is_op::<RethrowOp>(next, ctx)
            && next.deref(ctx).get_operand(0) == status
            && status.num_uses(ctx) == 1;
        (throws && readable(ctx, thrown.get_type(ctx))).then_some(())
    }

    fn instruction(&mut self, ptr: Ptr<Operation>) -> Option<()> {
        let ctx = self.ctx;
        if Operation::is_op::<RaiseOp>(ptr, ctx) {
            return self.raise(ptr);
        }
        // Its uses tell which variable they access.
        if Operation::is_op::<GlobalOp>(ptr, ctx) {
            return Some(());
        }
        let op = ptr.deref(ctx);
        let (operands, results): (Vec<_>, Vec<_>) =
            (op.operands().collect(), op.results().collect());
        let status = Operation::is_op::<RethrowOp>(ptr, ctx);
        let address = |v: &Value| status || GlobalOp::of(ctx, *v).is_some();
        if op.num_regions() != 0
            || (operands.iter().filter(|v| !address(v)).chain(&results))
                .any(|v| !readable(ctx, v.get_type(ctx)))
        {
            return None;
        }
        if let Some(call) = Operation::get_op::<CallOp>(ptr, ctx) {
            return self.call(&call, results.first().copied(), &operands);
        }
        match results.as_slice() {
            [] => self.effect(ptr, &operands),
            [result] => self.compute(ptr, *result, &operands),
            _ => None,
        }
    }
}

/// What the result types of an operation agree on. If they differ, the operands tell which one
/// applies. All answers then name the same operands, whose kinds differ.
fn answers(operator: Operator, performed: Vec<Performed>) -> Vec<Answer> {
    let mut kinds = performed.iter().map(|p| p.kind);
    let first = kinds.next();
    let differ = kinds.any(|kind| Some(kind) != first);
    let common: HashSet<_> = (performed.first().into_iter())
        .flat_map(|p| p.operands.iter().map(|operand| operand.name))
        .filter(|name| {
            let names = |p: &Performed| p.operands.iter().any(|operand| operand.name == *name);
            differ && performed.iter().all(names)
        })
        .collect();
    let mut answers: IndexMap<Vec<Operand>, Option<Kind>> = IndexMap::new();
    for Performed { mut operands, kind } in performed {
        operands.retain(|operand| common.contains(&operand.name));
        let agreed = answers.entry(operands).or_insert(kind);
        *agreed = match (*agreed, kind) {
            (a, b) if a == b => a,
            (Some(Kind::Record(_) | Kind::AnyRecord), Some(Kind::Record(_))) => {
                Some(Kind::AnyRecord)
            }
            _ => None,
        };
    }
    let answer = |(operands, kind): (_, Option<_>)| {
        Some(Answer {
            operator,
            operands,
            kind: kind?,
        })
    };
    answers.into_iter().filter_map(answer).collect()
}

// Block order is a serialization hint. A jump to an earlier block never lands.
fn postorder(
    ctx: &Context,
    block: Ptr<BasicBlock>,
    seen: &mut IndexSet<Ptr<BasicBlock>>,
    order: &mut Vec<Ptr<BasicBlock>>,
) {
    if !seen.insert(block) {
        return;
    }
    let b = block.deref(ctx);
    for i in (0..b.num_succ(ctx)).rev() {
        postorder(ctx, b.get_succ(ctx, i), seen, order);
    }
    order.push(block);
}

/// The body is `Unsupported` if the capture does not know all of its instructions.
pub(super) fn extract(
    lowered: &Lowered,
    interfaces: &Interfaces,
    f: &FuncOp,
    names: &mut Names,
) -> Mir {
    let ctx = &lowered.ctx;
    let mut capture = Capture {
        ctx,
        lowered,
        interfaces,
        names,
        blocks: f.get_region(ctx).iter(ctx).collect(),
        values: IndexSet::new(),
        performed: IndexMap::new(),
        layouts: IndexSet::new(),
        result: lowered.declaration(f).and_then(|d| d.result),
        body: Vec::new(),
    };
    let linkage = if perry_mir::is_exported(ctx, f) {
        Linkage::Export
    } else {
        Linkage::Internal
    };
    let extracted = (capture.symbol(f, linkage))
        .and_then(|symbol| Some((symbol, capture.function_body(f, linkage)?)));
    let (symbol, (args, inputs)) = extracted.unwrap_or_else(|| {
        capture.body = vec![MirOp::Unsupported];
        Default::default()
    });
    let reads = capture.reads();
    let performed = capture.performed.into_iter();
    let results = performed.flat_map(|(operator, all)| answers(operator, all));
    Mir {
        symbol,
        linkage,
        args,
        facts: Facts {
            inputs,
            answers: results.chain(reads).collect(),
        },
        body: capture.body,
    }
}
