//! Recognize the synchronous status check and the single-entry landing pad that consumes it.
use super::*;
use perry_mir::{CatchOp, CaughtOp};
use pliron::{
    builtin::{attributes::BoolAttr, op_interfaces::OneResultInterface},
    identifier::Identifier,
};

type Block = Ptr<BasicBlock>;

pub(super) const EXIT_ONLY: Identifier = Identifier::new("perry_exit_only");
// Matches the process.exit status in perry-frontend's MIR builder.
const EXIT_STATUS: u64 = 5;

enum Pad {
    Status,
    Exit,
    Handler(Value),
}

// The status test and its constant must have no other use.
fn branch(
    ctx: &Context,
    ops: &mut impl Iterator<Item = Ptr<Operation>>,
    status: Value,
    kind: CompareKind,
    code: u64,
    passed: &[Value],
) -> Option<(Block, Block)> {
    let constant = Operation::get_op::<ConstantOp>(ops.next()?, ctx)?;
    let attr = constant.get_attr_builtin_constant_value(ctx)?;
    let integer = attr.downcast_ref::<IntegerAttr>()?;
    let value = constant.get_result(ctx);
    (integer.get_type().deref(ctx).width() == 32
        && integer.value().to_u64() == code
        && value.num_uses(ctx) == 1)
        .then_some(())?;
    let test = ops.next()?;
    let compare = Operation::get_op::<CompareOp>(test, ctx)?;
    (*compare.get_attr_perry_compare_kind(ctx)? == kind
        && test.deref(ctx).operands().eq([status, value]))
    .then_some(())?;
    let condition = compare.get_result(ctx);
    let branch = ops.next()?;
    (ops.next().is_none()
        && Operation::is_op::<CondBrOp>(branch, ctx)
        && condition.num_uses(ctx) == 1)
        .then_some(())?;
    let branch = branch.deref(ctx);
    branch
        .operands()
        .eq(std::iter::once(condition).chain(passed.iter().copied()))
        .then_some(())?;
    let (yes, no) = (branch.get_successor(0), branch.get_successor(1));
    (yes.deref(ctx).get_num_arguments() == passed.len() && no.deref(ctx).get_num_arguments() == 0)
        .then_some((yes, no))
}

impl Capture<'_> {
    fn caught(
        &mut self,
        ptr: Ptr<Operation>,
        ops: &mut impl Iterator<Item = Ptr<Operation>>,
        pads: &mut HashMap<Block, Pad>,
    ) -> Option<()> {
        let ctx = self.ctx;
        Operation::get_op::<CallOp>(ptr.deref(ctx).get_prev()?, ctx)?;
        let status = ptr.deref(ctx).get_result(0);
        (status.num_uses(ctx) == 2).then_some(())?;
        let (landing, next) = branch(ctx, ops, status, CompareKind::Ne, 0, &[status])?;
        let block = landing.deref(ctx);
        let pending = block.get_argument(0);
        (pending.num_uses(ctx) == 3).then_some(())?;
        let (exit, handle) = branch(
            ctx,
            &mut block.iter(ctx),
            pending,
            CompareKind::Eq,
            EXIT_STATUS,
            &[],
        )?;
        let mut bypass = exit.deref(ctx).iter(ctx);
        let rethrow = bypass.next()?;
        Operation::get_op::<RethrowOp>(rethrow, ctx)?;
        let rethrow = rethrow.deref(ctx);
        (bypass.next().is_none()
            && rethrow.attributes.get::<BoolAttr>(&EXIT_ONLY) == Some(&BoolAttr::from(true))
            && rethrow.operands().eq([pending]))
        .then_some(())?;
        let first = handle.deref(ctx).get_head()?;
        let catch = Operation::get_op::<CatchOp>(first, ctx)?;
        first.deref(ctx).operands().eq([pending]).then_some(())?;
        for (block, pad) in [
            (landing, Pad::Status),
            (exit, Pad::Exit),
            (handle, Pad::Handler(catch.get_result(ctx))),
        ] {
            (block.num_preds(ctx) == 1 && pads.insert(block, pad).is_none()).then_some(())?;
        }
        let MirOp::Invoke(_, _, _, _, handler) = self.body.last_mut()? else {
            return None;
        };
        *handler = Some(self.blocks.get_index_of(&handle)?);
        self.body.push(MirOp::Br(Edge {
            label: self.blocks.get_index_of(&next)?,
            args: Vec::new(),
        }));
        Some(())
    }

    pub(super) fn blocks(&mut self, order: Vec<Block>) -> Option<()> {
        let ctx = self.ctx;
        let mut pads = HashMap::new();
        for block in order.into_iter().rev() {
            let label = self.blocks.get_index_of(&block)?;
            let b = block.deref(ctx);
            let mut ops = b.iter(ctx);
            match pads.remove(&block) {
                Some(Pad::Status | Pad::Exit) => continue,
                Some(Pad::Handler(value)) => {
                    ops.next()?;
                    let error = self.parameter(value)?;
                    self.body.push(MirOp::Block(label, vec![error]));
                }
                None if label != 0 => {
                    let params = b
                        .arguments()
                        .map(|v| self.parameter(v))
                        .collect::<Option<_>>()?;
                    self.body.push(MirOp::Block(label, params));
                }
                None => {}
            }
            while let Some(op) = ops.next() {
                if Operation::is_op::<CaughtOp>(op, ctx) {
                    self.caught(op, &mut ops, &mut pads)?;
                } else {
                    self.instruction(op)?;
                }
            }
        }
        pads.is_empty().then_some(())
    }
}
