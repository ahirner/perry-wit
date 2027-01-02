use super::{
    Lowered, Name, Names,
    data::{Def, Linkage, Literal, Mir, MirOp, Operator, Relation, Scalar, Slot, Sort},
    hir::{Callees, unary},
};
use indexmap::IndexSet;
use perry_hir::ir::UnaryOp;
use perry_mir::{
    Absence, Absent, AllocOp, BinaryKind, BinaryOp, BrOp, CallOp, CompareKind, CompareOp, CondBrOp,
    FieldGetOp, Intrinsic, IsAbsentOp, JsonBoxOp, NegateOp, NeverType, NotOp, RecordKind,
    RecordType, ReturnOp, SignatureType, StringConstOp, TruthyOp, WrapOp, present_type,
    stored_absence,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::{FPDoubleAttr, IntegerAttr},
        op_interfaces::{OneRegionInterface, SymbolOpInterface},
        ops::{ConstantOp, FuncOp},
        type_interfaces::FunctionTypeInterface,
        types::{IntegerType, Signedness},
    },
    context::{Context, Ptr},
    identifier::Identifier,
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
    Step(usize),
}

#[derive(PartialEq, Eq, Hash)]
enum Layout {
    Record(TypeHandle),
    Operands(Vec<Sort>),
}

struct Capture<'a> {
    ctx: &'a Context,
    lowered: &'a Lowered,
    callees: &'a Callees,
    names: &'a mut Names,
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
            let slots = match layout {
                &Layout::Record(ty) => {
                    let t = ty.deref(self.ctx);
                    let record = t.downcast_ref::<RecordType>().unwrap();
                    (record.fields().unwrap().iter())
                        .map(|(key, ty)| Slot {
                            name: self.property(key),
                            ty: self.sort(*ty),
                        })
                        .collect()
                }
                Layout::Operands(sorts) => (sorts.iter().enumerate())
                    .map(|(name, &ty)| Slot { name, ty })
                    .collect(),
            };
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

    fn step(&mut self, ty: Sort) -> Def {
        let id = self.values.len();
        self.values.insert(Origin::Step(id));
        Def { id, ty }
    }

    fn property(&mut self, key: &str) -> usize {
        self.names.insert_full(Name::Property(key.to_owned())).0
    }

    fn named(&mut self, name: Name, result: Scalar) -> Operator {
        Operator::Named(self.names.insert_full(name).0, result)
    }

    fn constant(&mut self, result: Def, name: Name) -> MirOp {
        MirOp::Constant(result, Literal::Named(self.names.insert_full(name).0))
    }

    /// Pass the operands to an operation in one record by position.
    fn operate(&mut self, result: Def, operator: Operator, operands: &[Def]) -> MirOp {
        let sorts = operands.iter().map(|d| d.ty).collect();
        let layout = self.layouts.insert_full(Layout::Operands(sorts)).0;
        let record = self.step(Sort::Record(layout));
        let args = operands.iter().map(|d| d.id).collect();
        let order = (0..operands.len()).collect();
        self.body.push(MirOp::Alloc(record, args, order));
        MirOp::Operate(result, operator, record.id)
    }

    /// The truth of a condition. The source tests it even if the target stores a Boolean.
    fn truth(&mut self, condition: Def) -> Def {
        let truth = self.step(Sort::Bit);
        let operation = self.operate(truth, Operator::Truthy, &[condition]);
        self.body.push(operation);
        truth
    }

    fn negate(&mut self, result: Def, bit: Def) -> MirOp {
        let never = self.step(Sort::Bit);
        self.body.push(MirOp::Constant(never, Literal::Bit(false)));
        self.operate(result, Operator::Compare(Relation::Equal), &[bit, never])
    }

    fn call(&mut self, symbol: &Identifier, result: Def, operands: &[Def]) -> Option<MirOp> {
        let declaration = self.lowered.declarations.get(symbol)?;
        let callee = self.callees.get(&declaration.id)?;
        let mut arguments = Vec::new();
        for (position, &read) in callee.reads.iter().enumerate() {
            arguments.push(if read {
                let held = declaration.parameters.iter().position(|&p| p == position)?;
                *operands.get(held)?
            } else {
                let unread = self.step(Sort::Opaque);
                let constant = self.constant(unread, Name::Unread);
                self.body.push(constant);
                unread
            });
        }
        let operator = self.named(Name::Function(declaration.id), callee.answer);
        Some(self.operate(result, operator, &arguments))
    }

    /// An operation whose meaning the validator does not know.
    fn operation(&mut self, op: Ptr<Operation>, result: Def, operands: &[Def]) -> Option<MirOp> {
        let ctx = self.ctx;
        if let Some(binary) = Operation::get_op::<BinaryOp>(op, ctx) {
            let name = match *binary.get_attr_perry_binary_kind(ctx)? {
                BinaryKind::Add => "+",
                BinaryKind::Sub => "-",
                BinaryKind::Mul => "*",
                BinaryKind::Div => "/",
                BinaryKind::Rem => "%",
                _ => return None,
            };
            let operator = self.named(Name::Operator(name), Scalar::Opaque);
            return Some(self.operate(result, operator, operands));
        }
        if Operation::is_op::<NegateOp>(op, ctx) {
            let operator = self.named(Name::Operator(unary(UnaryOp::Neg)), Scalar::Opaque);
            return Some(self.operate(result, operator, operands));
        }
        if Operation::is_op::<TruthyOp>(op, ctx) {
            return Some(self.operate(result, Operator::Truthy, operands));
        }
        if Operation::is_op::<NotOp>(op, ctx) {
            let truth = self.truth(operands[0]);
            return Some(self.negate(result, truth));
        }
        if let Some(call) = Operation::get_op::<CallOp>(op, ctx) {
            return self.call(call.get_attr_perry_callee(ctx)?.as_ref(), result, operands);
        }
        if let Some(compare) = Operation::get_op::<CompareOp>(op, ctx) {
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
                return Some(self.operate(result, operator, operands));
            }
            let equal = self.step(Sort::Bit);
            let operation = self.operate(equal, operator, operands);
            self.body.push(operation);
            return Some(self.negate(result, equal));
        }
        if let Some(test) = Operation::get_op::<IsAbsentOp>(op, ctx) {
            let name = match *test.get_attr_perry_absence(ctx)? {
                Absence::Null => Name::Null,
                Absence::Undefined => Name::Undefined,
                Absence::Both => return None,
            };
            let absent = self.step(Sort::Opaque);
            let constant = self.constant(absent, name);
            self.body.push(constant);
            let equal = Operator::Compare(Relation::Equal);
            return Some(self.operate(result, equal, &[operands[0], absent]));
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
                    return self.constant(*d, Name::Text(text.as_str().to_owned()));
                }
            }
            ([d], [], []) if let Some(absent) = stored_absence(ctx, ptr) => match absent {
                Absent::Null => return self.constant(*d, Name::Null),
                Absent::Undefined => return self.constant(*d, Name::Undefined),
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
                    return MirOp::FieldGet(*d, *receiver, self.property(field.as_str()));
                }
            }
            ([], [_], [left, right]) if Operation::get_op::<CondBrOp>(ptr, ctx).is_some() => {
                return MirOp::CondBr(self.truth(operands[0]).id, *left, *right);
            }
            ([], [v], [dst]) if Operation::get_op::<BrOp>(ptr, ctx).is_some() => {
                return MirOp::Br(*dst, *v);
            }
            ([], [v], []) if Operation::get_op::<ReturnOp>(ptr, ctx).is_some() => {
                return MirOp::Return(*v);
            }
            ([d], _, []) => {
                return (self.operation(ptr, *d, &operands)).unwrap_or(MirOp::Unsupported);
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

pub(super) fn exported(lowered: &Lowered, callees: &Callees, f: &FuncOp, names: &mut Names) -> Mir {
    match perry_mir::export_names(&lowered.ctx, f).as_slice() {
        [name] => {
            let name = Name::Export(name.as_str().to_owned());
            extract(lowered, callees, (name, f), names)
        }
        found => panic!("expected one export name, found {found:?}"),
    }
}

pub(super) fn extract(
    lowered: &Lowered,
    callees: &Callees,
    (name, f): (Name, &FuncOp),
    names: &mut Names,
) -> Mir {
    let ctx = &lowered.ctx;
    let blocks: IndexSet<_> = f.get_region(ctx).iter(ctx).collect();
    let mut order = Vec::new();
    postorder(ctx, blocks[0], &mut IndexSet::new(), &mut order);
    let declaration = lowered.declarations.get(&f.get_symbol_name(ctx));
    let mut capture = Capture {
        ctx,
        lowered,
        callees,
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
    let symbol = capture.names.insert_full(name).0;
    let args = capture.blocks[0]
        .deref(ctx)
        .arguments()
        .map(|v| capture.def(v))
        .collect();
    if declaration.is_none() || order.len() != capture.blocks.len() || perry_mir::is_async(ctx, f) {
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
        linkage: if perry_mir::is_exported(ctx, f) {
            Linkage::Export
        } else {
            Linkage::Internal
        },
        parameters: declaration.map_or_else(Vec::new, |d| d.parameters.clone()),
        inputs,
        output,
        entry: 0,
        args,
        layouts: capture.slots(),
        body: capture.body,
    }
}
