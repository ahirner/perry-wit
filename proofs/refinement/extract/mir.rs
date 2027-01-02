use super::{
    data::{Def, Literal, Mir, MirOp, Operator, Relation, Scalar, Slot, Sort},
    hir::{call, source_name, string, unary},
};
use indexmap::IndexSet;
use perry_hir::ir::UnaryOp;
use perry_mir::{
    Absence, Absent, AllocOp, BinaryKind, BinaryOp, BrOp, CallOp, CompareKind, CompareOp, CondBrOp,
    FieldGetOp, Intrinsic, IsAbsentOp, JsonBoxOp, NegateOp, NeverType, RecordKind, RecordType,
    ReturnOp, SignatureType, StringConstOp, TruthyOp, WrapOp, present_type, stored_absence,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        op_interfaces::OneRegionInterface,
        ops::{ConstantOp, FuncOp},
        type_interfaces::FunctionTypeInterface,
        types::{IntegerType, Signedness},
    },
    context::{Context, Ptr},
    linked_list::ContainsLinkedList,
    operation::Operation,
    r#type::{TypeHandle, Typed},
    value::Value,
};
use pliron_control::schema::ResultType;

/// A captured definition: a value of the function or a step that spells one of its operations.
#[derive(PartialEq, Eq, Hash)]
enum Origin {
    Value(Value),
    Step(Ptr<Operation>, usize),
}

#[derive(PartialEq, Eq, Hash)]
enum Layout {
    Record(TypeHandle),
    Operands(Vec<TypeHandle>),
}

struct Capture<'a> {
    ctx: &'a Context,
    names: &'a mut IndexSet<String>,
    blocks: IndexSet<Ptr<BasicBlock>>,
    values: IndexSet<Origin>,
    layouts: IndexSet<Layout>,
    body: Vec<MirOp>,
}

impl Capture<'_> {
    fn sort(&mut self, ty: TypeHandle) -> Sort {
        let t = ty.deref(self.ctx);
        if let Some(i) = t.downcast_ref::<IntegerType>()
            && i.width() == 1
            && i.signedness() == Signedness::Signless
        {
            return Sort::Bit;
        }
        if let Some(r) = t.downcast_ref::<RecordType>()
            && r.kind() == RecordKind::Object
            && r.fields().is_ok()
        {
            return Sort::Record(self.layouts.insert_full(Layout::Record(ty)).0);
        }
        if self.opaque(ty) {
            return Sort::Opaque;
        }
        Sort::Unsupported
    }

    fn opaque(&self, ty: TypeHandle) -> bool {
        use SignatureType::{BigInt, Json, Number, String};
        let value = present_type(self.ctx, ty);
        value.deref(self.ctx).is::<NeverType>()
            || [Number, String, BigInt, Json]
                .iter()
                .any(|ty| ty.matches(self.ctx, value))
    }

    fn slots(&mut self) -> Vec<Vec<Slot>> {
        let mut layouts = Vec::new();
        while let Some(layout) = self.layouts.get_index(layouts.len()) {
            let fields: Vec<(usize, TypeHandle)> = match layout {
                Layout::Record(ty) => {
                    let t = ty.deref(self.ctx);
                    let record = t.downcast_ref::<RecordType>().unwrap();
                    let fields = record.fields().unwrap();
                    (fields.iter())
                        .map(|(key, ty)| (self.names.insert_full(key.clone()).0, *ty))
                        .collect()
                }
                Layout::Operands(types) => types.iter().copied().enumerate().collect(),
            };
            let slots = (fields.into_iter())
                .map(|(name, ty)| Slot {
                    name,
                    ty: self.sort(ty),
                })
                .collect();
            layouts.push(slots);
        }
        layouts
    }

    fn def(&mut self, value: Value) -> Def {
        Def {
            id: self.values.insert_full(Origin::Value(value)).0,
            ty: self.sort(value.get_type(self.ctx)),
        }
    }

    fn step(&mut self, op: Ptr<Operation>, number: usize, ty: Sort) -> Def {
        Def {
            id: self.values.insert_full(Origin::Step(op, number)).0,
            ty,
        }
    }

    fn name(&mut self, name: &str) -> usize {
        self.names.insert_full(name.to_owned()).0
    }

    fn named(&mut self, name: &str, result: Scalar) -> Operator {
        Operator::Named(self.name(name), result)
    }

    fn constant(&mut self, result: Def, name: &str) -> MirOp {
        MirOp::Constant(result, Literal::Named(self.name(name)))
    }

    /// Pass the operands to an operation in one record by position.
    fn operate(
        &mut self,
        op: Ptr<Operation>,
        result: Def,
        operator: Operator,
        operands: Vec<Def>,
        types: Vec<TypeHandle>,
    ) -> MirOp {
        let layout = self.layouts.insert_full(Layout::Operands(types)).0;
        let record = self.step(op, 0, Sort::Record(layout));
        let order = (0..operands.len()).collect();
        let args = operands.into_iter().map(|d| d.id).collect();
        self.body.push(MirOp::Alloc(record, args, order));
        MirOp::Operate(result, operator, record.id)
    }

    fn negate(&mut self, op: Ptr<Operation>, result: Def, value: Def, bit: TypeHandle) -> MirOp {
        let never = self.step(op, 2, Sort::Bit);
        self.body.push(MirOp::Constant(never, Literal::Bit(false)));
        let layout = self.layouts.insert_full(Layout::Operands(vec![bit, bit])).0;
        let record = self.step(op, 3, Sort::Record(layout));
        self.body
            .push(MirOp::Alloc(record, vec![value.id, never.id], vec![0, 1]));
        MirOp::Operate(result, Operator::Compare(Relation::Equal), record.id)
    }

    /// An operation whose meaning the validator does not know.
    fn operation(&mut self, ptr: Ptr<Operation>, result: Def, operands: Vec<Def>) -> Option<MirOp> {
        let ctx = self.ctx;
        let op = ptr.deref(ctx);
        let types: Vec<_> = op.operands().map(|v| v.get_type(ctx)).collect();
        let scalar = match result.ty {
            Sort::Bit => Scalar::Bit,
            Sort::Opaque => Scalar::Opaque,
            _ => return None,
        };
        if let Some(binary) = Operation::get_op::<BinaryOp>(ptr, ctx) {
            let name = match *binary.get_attr_perry_binary_kind(ctx)? {
                BinaryKind::Add => "+",
                BinaryKind::Sub => "-",
                BinaryKind::Mul => "*",
                BinaryKind::Div => "/",
                BinaryKind::Rem => "%",
                _ => return None,
            };
            let operator = self.named(name, scalar);
            return Some(self.operate(ptr, result, operator, operands, types));
        }
        if Operation::is_op::<NegateOp>(ptr, ctx) {
            let operator = self.named(unary(UnaryOp::Neg), scalar);
            return Some(self.operate(ptr, result, operator, operands, types));
        }
        if Operation::is_op::<TruthyOp>(ptr, ctx) {
            return Some(self.operate(ptr, result, Operator::Truthy, operands, types));
        }
        if let Some(call_op) = Operation::get_op::<CallOp>(ptr, ctx) {
            let callee = call_op.get_attr_perry_callee(ctx)?.as_ref().to_string();
            let operator = self.named(&call(source_name(&callee)), scalar);
            return Some(self.operate(ptr, result, operator, operands, types));
        }
        if let Some(compare) = Operation::get_op::<CompareOp>(ptr, ctx) {
            let (relation, holds) = match *compare.get_attr_perry_compare_kind(ctx)? {
                CompareKind::Eq => (Relation::Equal, true),
                CompareKind::Ne => (Relation::Equal, false),
                CompareKind::Lt => (Relation::Less, true),
                CompareKind::Le => (Relation::LessEqual, true),
                CompareKind::Gt => (Relation::Greater, true),
                CompareKind::Ge => (Relation::GreaterEqual, true),
            };
            let operator = Operator::Compare(relation);
            if holds {
                return Some(self.operate(ptr, result, operator, operands, types));
            }
            let equal = self.step(ptr, 1, Sort::Bit);
            let operation = self.operate(ptr, equal, operator, operands, types);
            self.body.push(operation);
            return Some(self.negate(ptr, result, equal, op.get_result(0).get_type(ctx)));
        }
        if let Some(test) = Operation::get_op::<IsAbsentOp>(ptr, ctx) {
            let name = match *test.get_attr_perry_absence(ctx)? {
                Absence::Null => "null",
                Absence::Undefined => "undefined",
                Absence::Both => return None,
            };
            let absent = self.step(ptr, 1, Sort::Opaque);
            let constant = self.constant(absent, name);
            self.body.push(constant);
            let operands = vec![operands[0], absent];
            let equal = Operator::Compare(Relation::Equal);
            return Some(self.operate(ptr, result, equal, operands, vec![types[0]; 2]));
        }
        None
    }

    fn instruction(&mut self, ptr: Ptr<Operation>) -> MirOp {
        let ctx = self.ctx;
        let op = ptr.deref(ctx);
        let operands: Vec<_> = op.operands().map(|v| self.def(v)).collect();
        let args: Vec<_> = operands.iter().map(|d| d.id).collect();
        let results: Vec<_> = op.results().map(|v| self.def(v)).collect();
        let edges: Vec<_> = op
            .successors()
            .map(|b| self.blocks.get_index_of(&b).unwrap())
            .collect();
        if op.num_regions() != 0 {
            return MirOp::Unsupported;
        }
        match (results.as_slice(), args.as_slice(), edges.as_slice()) {
            ([d], [], []) if let Some(c) = Operation::get_op::<ConstantOp>(ptr, ctx) => {
                let Some(attr) = c.get_attr_builtin_constant_value(ctx) else {
                    return MirOp::Unsupported;
                };
                if let Some(n) = attr.downcast_ref::<FPDoubleAttr>() {
                    return MirOp::Constant(*d, Literal::Number(f64::from(n.clone()).to_bits()));
                }
                if let Some(n) = attr.downcast_ref::<IntegerAttr>()
                    && matches!(d.ty, Sort::Bit)
                    && n.get_type().to_handle() == op.get_result(0).get_type(ctx)
                {
                    return MirOp::Constant(*d, Literal::Bit(!n.value().is_zero()));
                }
            }
            ([d], [], []) if let Some(text) = Operation::get_op::<StringConstOp>(ptr, ctx) => {
                if let Some(text) = text.get_attr_perry_string_value(ctx) {
                    return self.constant(*d, &string(text.as_str()));
                }
            }
            ([d], [], []) if let Some(absent) = stored_absence(ctx, ptr) => match absent {
                Absent::Null => return self.constant(*d, "null"),
                Absent::Undefined => return self.constant(*d, "undefined"),
                _ => {}
            },
            ([d], _, []) if let Some(alloc) = Operation::get_op::<AllocOp>(ptr, ctx) => {
                if let Some(order) = alloc.get_attr_perry_field_order(ctx)
                    && alloc.get_attr_perry_capture_cell(ctx).is_none()
                {
                    let order = order.0.iter().map(|&i| i as usize).collect();
                    return MirOp::Alloc(*d, args, order);
                }
            }
            ([d], [], []) if perry_mir::intrinsic_of(ctx, ptr) == Some(Intrinsic::JsonObject) => {
                return MirOp::Open(*d);
            }
            ([d], [value], [])
                if Operation::is_op::<JsonBoxOp>(ptr, ctx)
                    || Operation::is_op::<WrapOp>(ptr, ctx) =>
            {
                return MirOp::View(*d, *value);
            }
            ([d], [receiver], []) if let Some(get) = Operation::get_op::<FieldGetOp>(ptr, ctx) => {
                if let Some(field) = get.get_attr_perry_get_field(ctx) {
                    return MirOp::FieldGet(*d, *receiver, self.name(field.as_str()));
                }
            }
            ([], [c], [left, right]) if Operation::get_op::<CondBrOp>(ptr, ctx).is_some() => {
                return MirOp::CondBr(*c, *left, *right);
            }
            ([], [v], [dst]) if Operation::get_op::<BrOp>(ptr, ctx).is_some() => {
                return MirOp::Br(*dst, *v);
            }
            ([], [v], []) if Operation::get_op::<ReturnOp>(ptr, ctx).is_some() => {
                return MirOp::Return(*v);
            }
            ([d], _, []) => {
                return (self.operation(ptr, *d, operands)).unwrap_or(MirOp::Unsupported);
            }
            _ => {}
        }
        MirOp::Unsupported
    }
}

// Block order is a serialization hint. The validator checks the labels of
// both successors and both incoming edges of every join.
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

pub(super) fn exported(ctx: &Context, f: &FuncOp, names: &mut IndexSet<String>) -> Mir {
    match perry_mir::export_names(ctx, f).as_slice() {
        [name] => extract(ctx, (name.as_str(), f), names),
        found => panic!("expected one export name, found {found:?}"),
    }
}

pub(super) fn extract(
    ctx: &Context,
    (name, f): (&str, &FuncOp),
    names: &mut IndexSet<String>,
) -> Mir {
    let blocks: IndexSet<_> = f.get_region(ctx).iter(ctx).collect();
    let mut order = Vec::new();
    postorder(ctx, blocks[0], &mut IndexSet::new(), &mut order);
    let mut capture = Capture {
        ctx,
        names,
        blocks,
        values: IndexSet::new(),
        layouts: IndexSet::new(),
        body: Vec::new(),
    };
    let signature = f.get_type(ctx).deref(ctx);
    let inputs = signature
        .arg_types()
        .into_iter()
        .map(|ty| capture.sort(ty))
        .collect();
    let output = match signature.res_types().as_slice() {
        [ty] => capture.sort(*ty),
        _ => Sort::Unsupported,
    };
    let symbol = capture.name(name);
    let args = capture.blocks[0]
        .deref(ctx)
        .arguments()
        .map(|v| capture.def(v))
        .collect();
    if order.len() != capture.blocks.len() || perry_mir::is_async(ctx, f) {
        capture.body.push(MirOp::Unsupported);
    }
    for block in order.into_iter().rev() {
        let label = capture.blocks.get_index_of(&block).unwrap();
        let b = block.deref(ctx);
        if label != 0 {
            let arguments = b.arguments().map(|v| capture.def(v)).collect();
            capture.body.push(MirOp::Block(label, arguments));
        }
        for ptr in b.iter(ctx) {
            let op = capture.instruction(ptr);
            capture.body.push(op);
        }
    }
    Mir {
        symbol,
        inputs,
        output,
        entry: 0,
        args,
        layouts: capture.slots(),
        body: capture.body,
    }
}
