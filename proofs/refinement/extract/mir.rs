use super::{
    Argument as Formal, Instance, Local, Lowered, Name, Names, Parameters, SourceAttribute,
    StaticFunctionOp, StaticFunctionType,
    data::{
        Answer, Argument, Contract, Edge, Facts, Held, Kind, Leaf, Linkage, Mir, MirOp, Operand,
        Operator, Relation, Slot,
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
    SignatureType, SlotType, StoreOp, StringConstOp, TruthyOp, UndefOp, WrapOp, absence,
    present_type, stored_absence,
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

/// The properties of a cell. One that is always initialized lacks `READY`.
const CELL: &str = "v";
const READY: &str = "ready";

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
    /// The positions of the variables that the source keeps in a cell.
    cells: HashSet<usize>,
}

/// What a property of a cell holds.
enum Content {
    Value,
    Ready,
}

/// What the types of one operation tell.
struct Performed {
    operands: Vec<Operand>,
    captures: Vec<Option<Kind>>,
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
    /// The values that hold a cell, and the cells that the function creates.
    cells: HashSet<Value>,
    created: Vec<usize>,
    /// The record types.
    layouts: IndexSet<TypeHandle>,
    /// The reads of a property that the record type lacks, by the names of both.
    absent: IndexSet<(usize, usize)>,
    body: Vec<MirOp>,
}

fn scalar(kind: Option<Kind>) -> Contract {
    Contract {
        kind,
        captures: Vec::new(),
    }
}

fn bit(ctx: &Context, ty: TypeHandle) -> bool {
    (ty.deref(ctx).downcast_ref::<IntegerType>())
        .is_some_and(|i| i.width() == 1 && i.signedness() == Signedness::Signless)
}

fn record<R>(ctx: &Context, ty: TypeHandle, read: impl FnOnce(&RecordType) -> R) -> Option<R> {
    ty.deref(ctx).downcast_ref::<RecordType>().map(read)
}

fn properties(ctx: &Context, ty: TypeHandle) -> Option<Vec<(String, TypeHandle)>> {
    record(ctx, ty, |r| r.properties().map(<[_]>::to_vec))?.ok()
}

fn pair<A, B>(a: Vec<A>, b: Vec<B>) -> Option<impl Iterator<Item = (A, B)>> {
    (a.len() == b.len()).then(|| a.into_iter().zip(b))
}

/// Whether a value holds nothing that an uninitialized cell would lose.
fn vacant(ctx: &Context, value: Value) -> bool {
    value.defining_op().is_some_and(|op| {
        Operation::is_op::<UndefOp>(op, ctx) || stored_absence(ctx, op) == Some(Absent::Undefined)
    })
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
        self.body.push(MirOp::Operate(result, operator, row, None));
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
        call: Option<(usize, Vec<Option<Kind>>)>,
    ) {
        let (instance, captures) = match call {
            Some((id, captures)) => (Some(id), captures),
            None => (None, Vec::new()),
        };
        let row = self.typed(operator, inputs, kind, captures);
        self.body
            .push(MirOp::Operate(result, operator, row, instance));
    }

    /// The row of the operands. Their types and the result type tell about the operation.
    fn typed(
        &mut self,
        operator: Operator,
        inputs: Vec<Input>,
        kind: Option<Kind>,
        captures: Vec<Option<Kind>>,
    ) -> usize {
        let operand = |input: &Input| {
            Some(Operand {
                name: input.slot.name,
                kind: input.kind?,
            })
        };
        self.performed.entry(operator).or_default().push(Performed {
            operands: inputs.iter().filter_map(operand).collect(),
            kind,
            captures,
        });
        self.row(inputs.into_iter().map(|input| input.slot).collect())
    }

    fn create(&mut self, result: usize, inputs: Vec<Input>, kind: Option<Kind>) {
        let shape = inputs.iter().map(|input| input.slot.name).collect();
        let new = Operator::New(self.name(Name::Object(shape)));
        self.perform(result, new, inputs, kind, None);
    }

    /// Pass the operands to an operation by position.
    fn positional(&mut self, result: usize, operator: Operator, operands: &[usize]) {
        let slots = operands.iter().enumerate();
        let slots = slots.map(|(name, &value)| Slot { name, value }).collect();
        self.operate(result, operator, slots);
    }

    fn payload(&self, ty: TypeHandle) -> Option<TypeHandle> {
        record(self.ctx, ty, |r| {
            let fields = r.fields().ok()?;
            let [(_, environment)] = fields else {
                return None;
            };
            (r.kind() == RecordKind::Callable).then_some(*environment)
        })?
    }

    fn closure(&self, ty: TypeHandle) -> Option<u32> {
        record(self.ctx, self.payload(ty)?, |r| {
            r.closure().map(|closure| closure.id)
        })?
    }

    fn capture_types(&self, ty: TypeHandle) -> Option<Vec<TypeHandle>> {
        let environment = self.environment(ty)?;
        let mut types = vec![None; environment.slots.iter().flatten().count()];
        for (position, (_, slot)) in pair(environment.slots, properties(self.ctx, ty)?)? {
            if let Some(position) = position {
                *types.get_mut(position)? = Some(slot);
            }
        }
        types.into_iter().collect()
    }

    fn contract(&mut self, ty: TypeHandle) -> Contract {
        let kind = self.kind(ty);
        let captures = self
            .payload(ty)
            .and_then(|env| self.capture_types(env))
            .into_iter()
            .flatten()
            .map(|slot| self.kind(slot))
            .collect();
        Contract { kind, captures }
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
        if let Some(ty) = perry_mir::typed::<StaticFunctionType>(ctx, ty) {
            return self.bare(ty.deref(ctx).function());
        }
        if let Some(code) = self.closure(ty) {
            return if self.interfaces.get(&code)?.captures.is_empty() {
                self.bare(code)
            } else {
                Some(Kind::Function(self.function(code)))
            };
        }
        if record(ctx, ty, |r| r.kind() == RecordKind::Object) == Some(true) {
            self.layouts.insert(ty);
            return Some(Kind::Record(self.name(Name::Layout(ty))));
        }
        [
            (Number, Kind::Number),
            (String, Kind::Text),
            (BigInt, Kind::BigInt),
        ]
        .into_iter()
        .find_map(|(signature, kind)| signature.matches(ctx, ty).then_some(kind))
    }

    /// The type of a record tells what reading a property results in.
    fn reads(&mut self) -> Vec<Answer> {
        let answer = |layout, operator, kind, captures| Answer {
            operator,
            operands: vec![Operand {
                name: 0,
                kind: Kind::Record(layout),
            }],
            captures,
            kind,
        };
        let absent = self.absent.iter();
        let mut answers: Vec<_> = absent
            .map(|&(layout, property)| {
                let get = Operator::Get(property);
                answer(layout, get, Kind::Undefined, Vec::new())
            })
            .collect();
        let mut layout = 0;
        while let Some(&ty) = self.layouts.get_index(layout) {
            let record = self.name(Name::Layout(ty));
            for (key, slot) in properties(self.ctx, ty).into_iter().flatten() {
                let Contract {
                    kind: Some(kind),
                    captures,
                } = self.contract(slot)
                else {
                    continue;
                };
                // The type does not tell a cell from an object.
                let read = (key == CELL).then_some(Operator::Read);
                let property = self.names.get_index_of(&Name::Property(key));
                let reads = property.map(Operator::Get).into_iter().chain(read);
                answers
                    .extend(reads.map(|operator| answer(record, operator, kind, captures.clone())));
            }
            layout += 1;
        }
        answers
    }

    fn environment(&self, ty: TypeHandle) -> Option<Environment> {
        let record = perry_mir::typed::<RecordType>(self.ctx, ty)?;
        let record = record.deref(self.ctx);
        let closure = record.closure()?;
        let source = &self.interfaces.get(&closure.id)?.captures;
        // A static function is no cell that contains it.
        for (binding, (_, ty)) in closure.captures.iter().zip(record.properties().ok()?) {
            if binding.is_some_and(|id| self.interfaces.cell(id))
                && StaticFunctionType::is(self.ctx, *ty)
            {
                return None;
            }
        }
        let position = |id: &u32| source.iter().position(|other| other == id);
        let slots: Vec<_> = (closure.captures.iter())
            .map(|captured| match captured {
                Some(id) => position(id).map(Some),
                None => Some(None),
            })
            .collect::<Option<_>>()?;
        let held: HashSet<_> = slots.iter().flatten().collect();
        let complete = held.len() == source.len() && slots.iter().flatten().count() == held.len();
        let cells = source.iter().enumerate();
        let cells = cells.filter(|(_, id)| self.interfaces.cell(**id));
        complete.then(|| Environment {
            cells: cells.map(|(position, _)| position).collect(),
            slots,
        })
    }

    /// Operands in insertion order. An omitted property is absent from the object.
    fn fields(
        &mut self,
        op: Ptr<Operation>,
        alloc: &AllocOp,
        ty: TypeHandle,
    ) -> Option<Vec<Input>> {
        let ctx = self.ctx;
        let names = properties(ctx, ty)?;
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
            let ((name, _), operand) = remaining.remove(&slot)?;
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

    /// The constant that a value holds.
    fn constant(&self, value: Value) -> Option<bool> {
        let constant = Operation::get_op::<ConstantOp>(value.defining_op()?, self.ctx)?;
        let attr = constant.get_attr_builtin_constant_value(self.ctx)?;
        Some(!attr.downcast_ref::<IntegerAttr>()?.value().is_zero())
    }

    /// What a field of a cell holds if the record type has it.
    fn content(&self, cell: Value, field: &str) -> Option<Content> {
        let ctx = self.ctx;
        let property = record(ctx, cell.get_type(ctx), |r| r.property(field))??;
        match field {
            _ if !self.cells.contains(&cell) => None,
            CELL => Some(Content::Value),
            READY if bit(ctx, property.ty) => Some(Content::Ready),
            _ => None,
        }
    }

    fn create_cell(&mut self, op: Ptr<Operation>, alloc: &AllocOp, result: Value) -> Option<()> {
        let ctx = self.ctx;
        let ty = result.get_type(ctx);
        let operands: Vec<_> = op.deref(ctx).operands().collect();
        let held: HashMap<_, _> = pair(properties(ctx, ty)?, operands)?
            .map(|((key, _), operand)| (key, operand))
            .collect();
        let value = *held.get(CELL)?;
        // A static function has no value to store.
        (!StaticFunctionType::is(ctx, value.get_type(ctx))).then_some(())?;
        let initialized = match held.get(READY) {
            Some(&ready) if bit(ctx, ready.get_type(ctx)) => self.constant(ready)?,
            Some(_) => return None,
            None => true,
        };
        (initialized || vacant(ctx, value)).then_some(())?;
        let Local(variable) = Local::of(ctx, alloc)?;
        let (id, variable) = (self.id(result), variable as usize);
        let initial = initialized.then(|| self.input(0, value));
        let kind = self.kind(ty);
        let row = self.typed(
            Operator::Cell(variable),
            initial.into_iter().collect(),
            kind,
            Vec::new(),
        );
        self.body.push(MirOp::Cell(id, variable, row));
        self.cells.insert(result);
        self.created.push(variable);
        Some(())
    }

    fn allocate(&mut self, op: Ptr<Operation>, alloc: &AllocOp, result: Value) -> Option<()> {
        let ctx = self.ctx;
        if alloc.get_attr_perry_capture_cell(ctx).is_some() {
            return self.create_cell(op, alloc, result);
        }
        let ty = result.get_type(ctx);
        let id = self.id(result);
        if let Some(environment) = self.environment(ty) {
            let operands: Vec<_> = op.deref(ctx).operands().collect();
            let mut slots = Vec::new();
            for (name, value) in pair(environment.slots, operands)? {
                let value = self.id(value);
                slots.extend(name.map(|name| Slot { name, value }));
            }
            // A function expects the captured variables in source order.
            slots.sort_by_key(|slot| slot.name);
            self.body.push(MirOp::Row(id, slots));
            return Some(());
        }
        if let Some(closure) = self.closure(ty) {
            let create = Operator::Closure(self.function(closure));
            let environment = self.id(op.deref(ctx).get_operand(0));
            self.body
                .push(MirOp::Operate(id, create, environment, None));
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
        if let Some(environment) = self.environment(ty) {
            let slot = record(ctx, ty, |r| r.property(field.as_str()))??;
            let name = (*environment.slots.get(slot.index)?)?;
            if environment.cells.contains(&name) {
                self.cells.insert(result);
            }
            self.body.push(MirOp::Project(id, from, name));
            return Some(());
        }
        if let Some(content) = self.content(receiver, field.as_str()) {
            let read = match content {
                Content::Value => Operator::Read,
                Content::Ready => Operator::Ready,
            };
            self.positional(id, read, &[from]);
            return Some(());
        }
        (record(ctx, ty, |r| r.kind()) == Some(RecordKind::Object)).then_some(())?;
        let property = self.property(field.as_str());
        if record(ctx, ty, |r| r.property(field.as_str()).is_none())? {
            let layout = self.name(Name::Layout(ty));
            self.absent.insert((layout, property));
        }
        self.positional(id, Operator::Get(property), &[from]);
        Some(())
    }

    /// The source variable that a module cell holds.
    fn variable(&mut self, slot: Value) -> Option<usize> {
        let Local(id) = Local::of(self.ctx, &GlobalOp::of(self.ctx, slot)?)?;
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
        self.perform(result, operator, inputs, None, None);
        Some(())
    }

    fn call(&mut self, call: &CallOp, result: Option<Value>, operands: &[Value]) -> Option<()> {
        use Formal::{Environment, Parameter};
        let ctx = self.ctx;
        let function = self.lowered.resolve(call)?;
        let instance = Instance::of(ctx, call)?;
        (Some(instance) == Instance::of(ctx, &function)).then_some(())?;
        let Parameters(params) = Parameters::of(ctx, &function)?;
        (operands.len() == params.len()).then_some(())?;
        let interface = self.interfaces.get(&instance.function)?;
        let held = |wanted: Formal| {
            operands
                .get(params.iter().position(|p| *p == wanted)?)
                .copied()
        };
        let reads = interface.reads.as_ref()?;
        if let Origin::Operation(operation) = interface.origin {
            let operands = (0..reads.len()).map(|position| held(Parameter(position as u32)));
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
            inputs.push(self.input(position + 1, held(Parameter(position as u32))?));
        }
        let (result, Contract { kind, captures }) = match result {
            Some(result) => (self.id(result), self.contract(result.get_type(ctx))),
            None => (self.step(), scalar(Some(Kind::Undefined))),
        };
        let operator = Operator::Call(self.function(instance.function));
        self.perform(
            result,
            operator,
            inputs,
            kind,
            Some((instance.specialization as usize, captures)),
        );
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
        let ty = result.get_type(ctx);
        let operator = match *operands {
            [] if Operation::is_op::<StaticFunctionOp>(op, ctx) => {
                let code = perry_mir::typed::<StaticFunctionType>(ctx, ty)?
                    .deref(ctx)
                    .function();
                let symbol = self.function(code);
                match self.interfaces.get(&code)?.origin {
                    Origin::Closure => self.operate(id, Operator::Closure(symbol), Vec::new()),
                    Origin::Declared | Origin::Operation(_) => {
                        self.body.push(MirOp::Function(id, symbol))
                    }
                }
                return Some(());
            }
            [] if let Some(constant) = Operation::get_op::<ConstantOp>(op, ctx) => {
                let attr = constant.get_attr_builtin_constant_value(ctx)?;
                let leaf = if let Some(n) = attr.downcast_ref::<FPDoubleAttr>() {
                    Leaf::Number(f64::from(n.clone()).to_bits())
                } else {
                    Leaf::Bit(!attr.downcast_ref::<IntegerAttr>()?.value().is_zero())
                };
                self.body.push(MirOp::Atom(id, leaf));
                return Some(());
            }
            [] if let Some(text) = Operation::get_op::<StringConstOp>(op, ctx) => {
                let text = text.get_attr_perry_string_value(ctx)?.as_str().to_owned();
                let leaf = Leaf::Text(self.name(Name::Text(text)));
                self.body.push(MirOp::Atom(id, leaf));
                return Some(());
            }
            [] if let Some(absent) = stored_absence(ctx, op) => {
                self.body.push(match absent {
                    Absent::Null => MirOp::Atom(id, Leaf::Null),
                    Absent::Undefined => MirOp::Atom(id, Leaf::Undefined),
                    Absent::Omitted => return Some(()),
                });
                return Some(());
            }
            [] if perry_mir::intrinsic_of(ctx, op) == Some(perry_mir::Intrinsic::JsonObject) => {
                let kind = self.kind(ty);
                self.create(id, Vec::new(), kind);
                return Some(());
            }
            _ if let Some(alloc) = Operation::get_op::<AllocOp>(op, ctx) => {
                return self.allocate(op, &alloc, result);
            }
            [from] if let Some(get) = Operation::get_op::<FieldGetOp>(op, ctx) => {
                return self.read(&get, from, result);
            }
            [slot] if Operation::is_op::<GlobalLoadOp>(op, ctx) => {
                let get = Operator::Get(self.variable(slot)?);
                let kind = self.kind(ty);
                self.perform(id, get, Vec::new(), kind, None);
                return Some(());
            }
            [from] if perry_mir::is_any::<(JsonBoxOp, WrapOp)>(ctx, op) => {
                let from = self.id(from);
                self.body.push(MirOp::Copy(id, from));
                return Some(());
            }
            [x, y] if let Some(compare) = Operation::get_op::<CompareOp>(op, ctx) => {
                let pair = [self.id(x), self.id(y)];
                return self.compare(&compare, id, &pair);
            }
            [x] if let Some(test) = Operation::get_op::<IsAbsentOp>(op, ctx) => {
                let value = self.id(x);
                match *test.get_attr_perry_absence(ctx)? {
                    Absence::Both => self.positional(id, Operator::Nullish, &[value]),
                    absence => {
                        let absent = self.atom(if absence == Absence::Null {
                            Leaf::Null
                        } else {
                            Leaf::Undefined
                        });
                        self.positional(id, Operator::Equal, &[value, absent]);
                    }
                }
                return Some(());
            }
            [_, _] if let Some(binary) = Operation::get_op::<BinaryOp>(op, ctx) => {
                self.operator(match *binary.get_attr_perry_binary_kind(ctx)? {
                    BinaryKind::Add => "+",
                    BinaryKind::Sub => "-",
                    BinaryKind::Mul => "*",
                    BinaryKind::Div => "/",
                    BinaryKind::Rem => "%",
                    _ => return None,
                })
            }
            [_] if Operation::is_op::<NegateOp>(op, ctx) => self.operator(unary(UnaryOp::Neg)),
            _ if let Some(error) = Operation::get_op::<ErrorNewOp>(op, ctx) => {
                self.operator(match *error.get_attr_perry_error_kind(ctx)? {
                    ErrorKind::Any => "new Error",
                    ErrorKind::ReferenceError => "new ReferenceError",
                    _ => return None,
                })
            }
            [_] if Operation::is_op::<TruthyOp>(op, ctx) => Operator::Truthy,
            [_] if Operation::is_op::<NotOp>(op, ctx) => Operator::Not,
            _ => return None,
        };
        let (inputs, kind) = (self.inputs(operands), self.kind(ty));
        self.perform(id, operator, inputs, kind, None);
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
        let instruction = match *operands {
            [receiver, value] if let Some(set) = Operation::get_op::<FieldSetOp>(op, ctx) => {
                let object = record(ctx, receiver.get_type(ctx), |r| r.kind());
                (object == Some(RecordKind::Object)).then_some(())?;
                let field = set.get_attr_perry_set_field(ctx)?;
                if let Some(content) = self.content(receiver, field.as_str()) {
                    return self.write_cell(receiver, content, value);
                }
                // A private write skips the insertion order of the object. Only cells have none.
                set.get_attr_perry_private_field(ctx)
                    .is_none()
                    .then_some(())?;
                let set = Operator::Set(self.property(field.as_str()));
                let (result, operands) = (self.step(), [self.id(receiver), self.id(value)]);
                self.positional(result, set, &operands);
                return Some(());
            }
            [cell, value] if Operation::is_op::<StoreOp>(op, ctx) => {
                let set = Operator::Set(self.variable(cell)?);
                let (result, value) = (self.step(), self.id(value));
                self.positional(result, set, &[value]);
                return Some(());
            }
            [test, ref passed @ ..] if Operation::is_op::<CondBrOp>(op, ctx) => {
                let [then, other]: [Edge; 2] = self.edges(op, passed)?.try_into().ok()?;
                MirOp::CondBr(self.id(test), then, other)
            }
            _ if Operation::is_op::<BrOp>(op, ctx) => {
                let [edge]: [Edge; 1] = self.edges(op, operands)?.try_into().ok()?;
                MirOp::Br(edge)
            }
            [] if Operation::is_op::<ReturnOp>(op, ctx) => {
                MirOp::Return(self.atom(Leaf::Undefined))
            }
            [value] if Operation::is_op::<ReturnOp>(op, ctx) => MirOp::Return(self.id(value)),
            [status] if Operation::is_op::<RethrowOp>(op, ctx) => {
                let raise = status.defining_op()?;
                Operation::is_op::<RaiseOp>(raise, ctx).then_some(())?;
                MirOp::Throw(self.id(raise.deref(ctx).get_operand(0)))
            }
            _ => return None,
        };
        self.body.push(instruction);
        Some(())
    }

    fn write_cell(&mut self, cell: Value, content: Content, value: Value) -> Option<()> {
        let (result, cell) = (self.step(), self.id(cell));
        match content {
            Content::Value => {
                let value = self.id(value);
                self.positional(result, Operator::Write, &[cell, value]);
            }
            Content::Ready => {
                self.constant(value)?.then_some(())?;
                self.positional(result, Operator::Initialize, &[cell]);
            }
        }
        Some(())
    }

    fn parameter(&mut self, value: Value) -> Option<usize> {
        readable(self.ctx, value.get_type(self.ctx)).then(|| self.id(value))
    }

    /// What each argument holds, and what is known about the inputs of the source.
    fn entry(&mut self, f: &FuncOp, linkage: Linkage) -> Option<(Vec<Argument>, Vec<Contract>)> {
        let ctx = self.ctx;
        let declaration = Instance::of(ctx, f)?;
        let Parameters(parameters) = Parameters::of(ctx, f)?;
        let interface = self.interfaces.get(&declaration.function)?;
        let captures = interface.captures.len();
        let count = captures + interface.reads.as_ref()?.len();
        let mut facts: Vec<_> = (0..count).map(|_| scalar(None)).collect();
        let values: Vec<_> = self.blocks.first()?.deref(ctx).arguments().collect();
        (values.len() == parameters.len()).then_some(())?;
        let mut args = Vec::new();
        for (argument, value) in parameters.iter().zip(values) {
            let ty = value.get_type(ctx);
            // Nothing can call this specialization.
            if ty.deref(ctx).is::<NeverType>() {
                return None;
            }
            let id = self.parameter(value)?;
            let held = match *argument {
                Formal::Environment => {
                    let slots = self.capture_types(ty)?;
                    if slots.len() != captures {
                        return None;
                    }
                    for (fact, slot) in facts.iter_mut().zip(slots) {
                        *fact = self.contract(slot);
                    }
                    Held::Environment
                }
                Formal::Parameter(position) => {
                    *facts.get_mut(captures + position as usize)? = self.contract(ty);
                    Held::Parameter(position as usize)
                }
            };
            args.push(Argument { id, held });
        }
        // The host knows only the signature in the source.
        let facts = match linkage {
            Linkage::Export => interface.converted.iter().copied().map(scalar).collect(),
            Linkage::Internal => facts,
        };
        Some((args, facts))
    }

    fn function_body(
        &mut self,
        f: &FuncOp,
        linkage: Linkage,
    ) -> Option<(Vec<Argument>, Vec<Contract>)> {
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
        // Its uses tell which variable they access. An undefined value has no use that matters.
        if perry_mir::is_any::<(GlobalOp, UndefOp)>(ctx, ptr) {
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
    let mut answers = IndexMap::new();
    for Performed {
        mut operands,
        kind,
        captures,
    } in performed
    {
        operands.retain(|operand| common.contains(&operand.name));
        let (agreed, held) = answers
            .entry(operands)
            .or_insert_with(|| (kind, captures.clone()));
        if *held != captures {
            held.clear();
        }
        *agreed = match (*agreed, kind) {
            (a, b) if a == b => a,
            (Some(Kind::Record(_) | Kind::AnyRecord), Some(Kind::Record(_))) => {
                Some(Kind::AnyRecord)
            }
            _ => None,
        };
    }
    let answer = |(operands, (kind, captures)): (_, (Option<_>, _))| {
        Some(Answer {
            operator,
            operands,
            kind: kind?,
            captures,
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
    instance: Instance,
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
        cells: HashSet::new(),
        created: Vec::new(),
        layouts: IndexSet::new(),
        absent: IndexSet::new(),
        body: Vec::new(),
    };
    let linkage = if perry_mir::is_exported(ctx, f) {
        Linkage::Export
    } else {
        Linkage::Internal
    };
    let symbol = capture.function(instance.function);
    let exports = perry_mir::export_names(ctx, f)
        .into_iter()
        .map(|name| capture.name(Name::Export(name.as_str().to_owned())))
        .collect();
    let captures = interfaces
        .get(&instance.function)
        .map_or(0, |i| i.captures.len());
    let (args, inputs) = capture.function_body(f, linkage).unwrap_or_else(|| {
        capture.body = vec![MirOp::Unsupported];
        Default::default()
    });
    use pliron::builtin::type_interfaces::FunctionTypeInterface;
    let result = match f.get_type(ctx).deref(ctx).res_types().as_slice() {
        [] => scalar(Some(Kind::Undefined)),
        [ty] => capture.contract(*ty),
        _ => scalar(None),
    };
    let reads = capture.reads();
    let performed = capture.performed.into_iter();
    let results = performed.flat_map(|(operator, all)| answers(operator, all));
    Mir {
        instance: instance.specialization as usize,
        captures,
        exports,
        result,
        symbol,
        linkage,
        args,
        facts: Facts {
            inputs,
            answers: results.chain(reads).collect(),
        },
        private: capture.created,
        body: capture.body,
    }
}
