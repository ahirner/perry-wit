//! Record layouts, closure environments and shared cells.
use super::*;

/// Whether a value holds nothing that an uninitialized cell would lose.
fn vacant(ctx: &Context, value: Value) -> bool {
    value.defining_op().is_some_and(|op| {
        Operation::is_op::<UndefOp>(op, ctx) || stored_absence(ctx, op) == Some(Absent::Undefined)
    })
}

impl Capture<'_> {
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
    pub(super) fn content(&self, cell: Value, field: &str) -> Option<Content> {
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

    pub(super) fn allocate(
        &mut self,
        op: Ptr<Operation>,
        alloc: &AllocOp,
        result: Value,
    ) -> Option<()> {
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

    pub(super) fn read(&mut self, get: &FieldGetOp, receiver: Value, result: Value) -> Option<()> {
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

    pub(super) fn write_cell(&mut self, cell: Value, content: Content, value: Value) -> Option<()> {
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
}
