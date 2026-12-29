//! Shared branch definitions for pliron dialects with distinct condition representations.
//!
//! Adapted from `pliron-llvm` (Apache-2.0, The pliron contributors).

pub mod graph;
pub mod liveness;
pub mod schema;

use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{
            BranchOpInterface, OneRegionInterface, SingleBlockRegionInterface, SymbolOpInterface,
            SymbolUserOpInterface,
        },
        ops::{FuncOp, ModuleOp},
    },
    context::{Context, Ptr},
    identifier::Identifier,
    linked_list::ContainsLinkedList,
    op::op_cast,
    operation::Operation,
    utils::table::ISet,
    value::Value,
};
use std::{collections::HashMap, hash::Hash, ops::Range};

/// The destination and operand segment of each branch arm, in successor order.
fn branch_segments(
    ctx: &Context,
    op: Ptr<Operation>,
) -> impl Iterator<Item = (Ptr<BasicBlock>, Range<usize>)> + '_ {
    let count = op.deref(ctx).get_num_successors();
    let segments = if count == 0 {
        Vec::new()
    } else {
        let dynamic = Operation::get_op_dyn(op, ctx);
        op_cast::<dyn BranchOpInterface>(dynamic.as_ref()).map_or_else(Vec::new, |branch| {
            let op_ref = op.deref(ctx);
            (0..count)
                .map(|index| {
                    (
                        op_ref.get_successor(index),
                        branch.successor_operand_range(ctx, index),
                    )
                })
                .collect()
        })
    };
    segments.into_iter()
}

/// Pair each forwarded operand position with the block argument it defines.
pub fn forwarded_arguments(
    ctx: &Context,
    op: Ptr<Operation>,
) -> impl Iterator<Item = (usize, Value)> + '_ {
    branch_segments(ctx, op).flat_map(move |(block, range)| {
        range
            .enumerate()
            .map(move |(index, position)| (position, block.deref(ctx).get_argument(index)))
    })
}

pub struct ForwardedOperand {
    pub block: Ptr<BasicBlock>,
    pub argument: Value,
    pub arm_operands: Range<usize>,
}

/// The branch arm and destination argument for this operand position.
pub fn forwarded_operand(
    ctx: &Context,
    op: Ptr<Operation>,
    position: usize,
) -> Option<ForwardedOperand> {
    let count = op.deref(ctx).get_num_successors();
    if count == 0 {
        return None;
    }
    let dynamic = Operation::get_op_dyn(op, ctx);
    let branch = op_cast::<dyn BranchOpInterface>(dynamic.as_ref())?;
    let op_ref = op.deref(ctx);
    for index in 0..count {
        let arm_operands = branch.successor_operand_range(ctx, index);
        if arm_operands.contains(&position) {
            let block = op_ref.get_successor(index);
            let argument = block.deref(ctx).get_argument(position - arm_operands.start);
            return Some(ForwardedOperand {
                block,
                argument,
                arm_operands,
            });
        }
    }
    None
}

/// Expand each distinct node once. A step appends its successors to the same set.
pub fn reachable<T: Clone + Eq + Hash>(
    mut nodes: ISet<T>,
    mut expand: impl FnMut(T, &mut dyn FnMut(T)),
) -> ISet<T> {
    let mut i = 0;
    while let Some(node) = nodes.get_index(i).cloned() {
        i += 1;
        expand(node, &mut |next| {
            nodes.insert(next);
        });
    }
    nodes
}

/// Transitive symbol uses of module functions, including imported callees.
pub fn reachable_symbols(
    ctx: &Context,
    functions: &[FuncOp],
    roots: ISet<Identifier>,
) -> ISet<Identifier> {
    let by_name: HashMap<_, _> = functions
        .iter()
        .map(|f| (f.get_symbol_name(ctx), f))
        .collect();
    reachable(roots, |name, visit| {
        if let Some(function) = by_name.get(&name) {
            for block in function.get_region(ctx).iter(ctx) {
                for op in block.iter(ctx) {
                    if let Some(user) = op_cast::<dyn SymbolUserOpInterface>(
                        Operation::get_op_dyn(op, ctx).as_ref(),
                    ) {
                        user.used_symbols(ctx).into_iter().for_each(&mut *visit);
                    }
                }
            }
        }
    })
}

/// Direct function declarations of a module in source order.
pub fn functions(module: Ptr<Operation>, ctx: &Context) -> Vec<FuncOp> {
    let Some(module) = Operation::get_op::<ModuleOp>(module, ctx) else {
        return Vec::new();
    };
    module
        .get_body(ctx, 0)
        .deref(ctx)
        .iter(ctx)
        .filter_map(|op| Operation::get_op::<FuncOp>(op, ctx))
        .collect()
}

/// Define `BrOp`, `CondBrOp`, and `ReturnOp` in a module importing pliron.
/// The predicate checks the dialect's condition type, while operation names and errors remain local.
#[macro_export]
macro_rules! control_flow_ops {
    ($branch:literal, $conditional:literal, $return:literal, $table:literal, $valid_index:expr, $valid:expr, $description:literal) => {
        use core::ops::Range;
        use pliron::{
            basic_block::BasicBlock,
            builtin::op_interfaces::{
                BranchOpInterface, IsTerminatorInterface, NResultsInterface, NSuccsInterface,
                OneSuccInterface, OperandSegmentInterface,
            },
            combine::Parser,
            common_traits::{Named, Verify},
            context::{Context, Ptr},
            derive::{op_interface_impl, pliron_op},
            identifier::Identifier,
            input_err,
            irfmt::{
                parsers::{block_opd_parser, delimited_list_parser, spaced, ssa_opd_parser},
                printers::iter_with_sep,
            },
            location::Location,
            op::{Op, OpObj},
            operation::Operation,
            parsable::{Parsable, ParseResult, StateStream, StreamLocation},
            printable::{ListSeparator, Printable},
            result::Result,
            value::Value,
            verify_err,
        };

        /// Unconditional branch passing its operands as the destination's block arguments.
        #[pliron_op(
                    name = $branch,
                    format = "succ($0) `(` operands(CharSpace(`,`)) `)`",
                    interfaces = [IsTerminatorInterface, NResultsInterface<0>, OneSuccInterface],
                    verifier = "succ"
                )]
        pub struct BrOp;

        impl BrOp {
            pub fn new(ctx: &mut Context, dest: Ptr<BasicBlock>, args: Vec<Value>) -> Self {
                Operation::new_op::<Self>(ctx, vec![], args, vec![dest], 0)
            }
        }

        #[op_interface_impl]
        impl BranchOpInterface for BrOp {
            fn verify_successor_operand_layout(&self, ctx: &Context) -> Result<()> {
                <Self as OneSuccInterface>::verify(self, ctx)
            }

            fn successor_operand_range(&self, ctx: &Context, succ_idx: usize) -> Range<usize> {
                assert_eq!(succ_idx, 0, concat!($branch, " has one successor"));
                0..self.get_operation().deref(ctx).get_num_operands()
            }

            fn add_successor_operand(
                &self,
                ctx: &mut Context,
                succ_idx: usize,
                operand: Value,
            ) -> usize {
                assert_eq!(succ_idx, 0, concat!($branch, " has one successor"));
                Operation::push_operand(self.get_operation(), ctx, operand)
            }

            fn remove_successor_operand(
                &self,
                ctx: &mut Context,
                succ_idx: usize,
                arg_idx: usize,
            ) -> Value {
                assert_eq!(succ_idx, 0, concat!($branch, " has one successor"));
                Operation::remove_operand(self.get_operation(), ctx, arg_idx)
            }
        }

        /// Conditional branch with separate block arguments for each destination.
        #[pliron_op(
                    name = $conditional,
                    interfaces = [IsTerminatorInterface, NResultsInterface<0>, NSuccsInterface<2>],
                    operands = (condition)
                )]
        pub struct CondBrOp;

        impl CondBrOp {
            pub fn new(
                ctx: &mut Context,
                condition: Value,
                then_dest: Ptr<BasicBlock>,
                then_args: Vec<Value>,
                else_dest: Ptr<BasicBlock>,
                else_args: Vec<Value>,
            ) -> Self {
                let (operands, sizes) =
                    Self::compute_segment_sizes(vec![vec![condition], then_args, else_args]);
                let op =
                    Operation::new_op::<Self>(ctx, vec![], operands, vec![then_dest, else_dest], 0);
                op.set_operand_segment_sizes(ctx, sizes);
                op
            }
        }

        #[derive(Debug)]
        enum CondBrErr {
            Condition,
            ConditionCount(u32),
        }

        impl core::fmt::Display for CondBrErr {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                match self {
                    Self::Condition => {
                        write!(
                            f,
                            concat!($conditional, " condition must be ", $description)
                        )
                    }
                    Self::ConditionCount(count) => write!(
                        f,
                        concat!(
                            $conditional,
                            " needs exactly one condition operand, found {}"
                        ),
                        count
                    ),
                }
            }
        }

        impl core::error::Error for CondBrErr {}

        impl Verify for CondBrOp {
            fn verify(&self, ctx: &Context) -> Result<()> {
                let count = self.segment_size(ctx, 0);
                if count != 1 {
                    verify_err!(self.loc(ctx), CondBrErr::ConditionCount(count))?
                }
                if !($valid)(ctx, self.get_operand_condition(ctx)) {
                    verify_err!(self.loc(ctx), CondBrErr::Condition)?
                }
                Ok(())
            }
        }

        #[op_interface_impl]
        impl OperandSegmentInterface for CondBrOp {
            fn expected_num_segments(&self, _ctx: &Context) -> Option<usize> {
                Some(3)
            }
        }

        #[op_interface_impl]
        impl BranchOpInterface for CondBrOp {
            fn verify_successor_operand_layout(&self, ctx: &Context) -> Result<()> {
                <Self as OperandSegmentInterface>::verify(self, ctx)?;
                <Self as NSuccsInterface<2>>::verify(self, ctx)
            }

            fn successor_operand_range(&self, ctx: &Context, succ_idx: usize) -> Range<usize> {
                assert!(succ_idx < 2, concat!($conditional, " has two successors"));
                self.segment_range(ctx, succ_idx + 1)
            }

            fn add_successor_operand(
                &self,
                ctx: &mut Context,
                succ_idx: usize,
                operand: Value,
            ) -> usize {
                self.push_to_segment(ctx, succ_idx + 1, operand)
            }

            fn remove_successor_operand(
                &self,
                ctx: &mut Context,
                succ_idx: usize,
                arg_idx: usize,
            ) -> Value {
                self.remove_from_segment(ctx, succ_idx + 1, arg_idx)
            }
        }

        impl Printable for CondBrOp {
            fn fmt(
                &self,
                ctx: &Context,
                state: &pliron::printable::State,
                f: &mut core::fmt::Formatter<'_>,
            ) -> core::fmt::Result {
                let op = self.get_operation().deref(ctx);
                let args = |index| {
                    iter_with_sep(
                        self.successor_operands(ctx, index).into_iter(),
                        ListSeparator::CharSpace(','),
                    )
                };
                write!(
                    f,
                    "{} if {} ^{}({}) else ^{}({})",
                    Self::get_opid_static(),
                    op.get_operand(0).print(ctx, state),
                    op.get_successor(0).deref(ctx).unique_name(ctx),
                    args(0).print(ctx, state),
                    op.get_successor(1).deref(ctx).unique_name(ctx),
                    args(1).print(ctx, state),
                )
            }
        }

        impl Parsable for CondBrOp {
            type Arg = Vec<(Identifier, Location)>;
            type Parsed = OpObj;

            fn parse<'a>(
                state_stream: &mut StateStream<'a>,
                results: Self::Arg,
            ) -> ParseResult<'a, Self::Parsed> {
                if !results.is_empty() {
                    input_err!(
                        state_stream.loc(),
                        pliron::builtin::op_interfaces::NResultsVerifyErr(0, results.len())
                    )?
                }
                let keyword =
                    |word: &'static str| spaced(pliron::combine::parser::char::string(word));
                let args = || delimited_list_parser('(', ')', ',', ssa_opd_parser());
                let ((((condition, then_dest), then_args), (else_dest, else_args)), committed) =
                    keyword("if")
                        .with(spaced(ssa_opd_parser()))
                        .and(spaced(block_opd_parser()))
                        .and(args())
                        .and(keyword("else").with(spaced(block_opd_parser()).and(args())))
                        .parse_stream(state_stream)
                        .into_result()?;
                let op = CondBrOp::new(
                    state_stream.state.ctx,
                    condition,
                    then_dest,
                    then_args,
                    else_dest,
                    else_args,
                );
                Ok((OpObj::new(op), committed))
            }
        }

        /// `br_table`: jump to `successor[index]`, or to the last successor (the default) when
        /// `index` is out of range. Successors take no arguments (Wasm `br_table` passes the same
        /// values to every target), so a target that needs some is reached through a block that
        /// supplies them.
        #[pliron_op(
            name = $table,
            format = "$0 ` [` successors(CharSpace(`,`)) `]`",
            interfaces = [IsTerminatorInterface, NResultsInterface<0>],
            operands = (index)
        )]
        pub struct BrTableOp;

        impl BrTableOp {
            /// `targets[index]`, otherwise `default`.
            pub fn new(
                ctx: &mut Context,
                index: Value,
                targets: Vec<Ptr<BasicBlock>>,
                default: Ptr<BasicBlock>,
            ) -> Self {
                let mut successors = targets;
                successors.push(default);
                Operation::new_op::<Self>(ctx, vec![], vec![index], successors, 0)
            }
        }

        #[derive(Debug, thiserror::Error)]
        enum BrTableErr {
            #[error("branch table needs a default successor")]
            Default,
            #[error("invalid branch table index type")]
            Index,
            #[error("branch table needs one index and no successor operands, found {0} operands")]
            Operands(usize),
        }

        impl Verify for BrTableOp {
            fn verify(&self, ctx: &Context) -> Result<()> {
                self.verify_successor_operand_layout(ctx)?;
                let operation = self.get_operation().deref(ctx);
                if !($valid_index)(ctx, operation.get_operand(0)) {
                    verify_err!(self.loc(ctx), BrTableErr::Index)?
                }
                Ok(())
            }
        }

        #[op_interface_impl]
        impl BranchOpInterface for BrTableOp {
            fn verify_successor_operand_layout(&self, ctx: &Context) -> Result<()> {
                let operation = self.get_operation().deref(ctx);
                if operation.get_num_operands() != 1 {
                    verify_err!(
                        self.loc(ctx),
                        BrTableErr::Operands(operation.get_num_operands())
                    )?
                }
                if operation.successors().next().is_none() {
                    verify_err!(self.loc(ctx), BrTableErr::Default)?
                }
                Ok(())
            }

            fn successor_operand_range(&self, _ctx: &Context, _succ_idx: usize) -> Range<usize> {
                1..1
            }

            fn add_successor_operand(&self, _ctx: &mut Context, _: usize, _: Value) -> usize {
                panic!("branch table successors take no operands")
            }

            fn remove_successor_operand(&self, _ctx: &mut Context, _: usize, _: usize) -> Value {
                panic!("branch table successors take no operands")
            }
        }

        /// Function return of zero or more values.
        #[pliron_op(
                    name = $return,
                    format = "operands(CharSpace(`,`))",
                    interfaces = [IsTerminatorInterface, NResultsInterface<0>],
                    verifier = "succ"
                )]
        pub struct ReturnOp;

        impl ReturnOp {
            pub fn new(ctx: &mut Context, values: Vec<Value>) -> Self {
                Operation::new_op::<Self>(ctx, vec![], values, vec![], 0)
            }
        }
    };
}
