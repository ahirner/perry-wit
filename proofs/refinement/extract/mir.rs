use super::data::{Def, Mir, MirOp, Slot, Sort};
use indexmap::IndexSet;
use perry_mir::{
    AllocOp, BrOp, CondBrOp, FieldGetOp, Intrinsic, JsonBoxOp, JsonType, RecordKind, RecordType,
    ReturnOp,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        attributes::IntegerAttr,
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

struct Capture<'a> {
    ctx: &'a Context,
    names: &'a mut IndexSet<String>,
    blocks: IndexSet<Ptr<BasicBlock>>,
    values: IndexSet<Value>,
    records: IndexSet<TypeHandle>,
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
            return Sort::Record(self.records.insert_full(ty).0);
        }
        if t.is::<JsonType>() {
            return Sort::Open;
        }
        Sort::Unsupported
    }

    fn layouts(&mut self) -> Vec<Vec<Slot>> {
        let mut layouts = Vec::new();
        while let Some(&ty) = self.records.get_index(layouts.len()) {
            let t = ty.deref(self.ctx);
            let record = t.downcast_ref::<RecordType>().unwrap();
            let fields = record
                .fields()
                .unwrap()
                .iter()
                .map(|(key, ty)| Slot {
                    name: self.names.insert_full(key.clone()).0,
                    ty: self.sort(*ty),
                })
                .collect();
            layouts.push(fields);
        }
        layouts
    }

    fn def(&mut self, value: Value) -> Def {
        Def {
            id: self.values.insert_full(value).0,
            ty: self.sort(value.get_type(self.ctx)),
        }
    }

    fn instruction(&mut self, ptr: Ptr<Operation>) -> MirOp {
        let ctx = self.ctx;
        let op = ptr.deref(ctx);
        let args: Vec<_> = op
            .operands()
            .map(|v| self.values.insert_full(v).0)
            .collect();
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
                if let Some(attr) = c.get_attr_builtin_constant_value(ctx)
                    && let Some(n) = attr.downcast_ref::<IntegerAttr>()
                    && n.get_type().to_handle() == op.get_result(0).get_type(ctx)
                {
                    return MirOp::Constant(*d, !n.value().is_zero());
                }
            }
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
            ([d], [record], []) if Operation::is_op::<JsonBoxOp>(ptr, ctx) => {
                return MirOp::Box(*d, *record);
            }
            ([d], [receiver], []) if let Some(get) = Operation::get_op::<FieldGetOp>(ptr, ctx) => {
                if let Some(field) = get.get_attr_perry_get_field(ctx) {
                    let name = self.names.insert_full(field.as_str().to_owned()).0;
                    return MirOp::FieldGet(*d, *receiver, name);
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

pub(super) fn extract(ctx: &Context, f: &FuncOp, names: &mut IndexSet<String>) -> Mir {
    let blocks: IndexSet<_> = f.get_region(ctx).iter(ctx).collect();
    let mut order = Vec::new();
    postorder(ctx, blocks[0], &mut IndexSet::new(), &mut order);
    let mut capture = Capture {
        ctx,
        names,
        blocks,
        values: IndexSet::new(),
        records: IndexSet::new(),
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
    let export = match perry_mir::export_names(ctx, f).as_slice() {
        [name] => name.as_str().to_owned(),
        names => panic!("expected one export name, found {names:?}"),
    };
    let symbol = capture.names.insert_full(export).0;
    let args = capture.blocks[0]
        .deref(ctx)
        .arguments()
        .map(|v| capture.def(v))
        .collect();
    let mut body = Vec::new();
    if order.len() != capture.blocks.len() || perry_mir::is_async(ctx, f) {
        body.push(MirOp::Unsupported);
    }
    for block in order.into_iter().rev() {
        let label = capture.blocks.get_index_of(&block).unwrap();
        let b = block.deref(ctx);
        if label != 0 {
            body.push(MirOp::Block(
                label,
                b.arguments().map(|v| capture.def(v)).collect(),
            ));
        }
        body.extend(b.iter(ctx).map(|p| capture.instruction(p)));
    }
    Mir {
        symbol,
        inputs,
        output,
        entry: 0,
        args,
        layouts: capture.layouts(),
        body,
    }
}
