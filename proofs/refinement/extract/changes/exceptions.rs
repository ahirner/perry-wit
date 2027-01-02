//! Live changes to exception payloads, propagation and catch dispatch.
use super::*;
use perry_mir::{CatchOp, CaughtOp};
use pliron::linked_list::LinkedList;

const THROWS: &str =
    "export function f(a: boolean, n: number): number { if (a) throw n; return n; }";

pub(super) const CHANGES: &[Change] = &[
    Change {
        name: "exception resumes the normal path",
        text: programs::CAUGHT,
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            let check = operations::<CompareOp>(ctx, f).into_iter().next()?;
            (*check.get_attr_perry_compare_kind(ctx)? == CompareKind::Ne).then_some(())?;
            check.set_attr_perry_compare_kind(ctx, CompareKind::Eq);
            Some(())
        },
    },
    Change {
        name: "catch returns the normal value",
        text: programs::CAUGHT,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let catch = operations::<CatchOp>(ctx, f).into_iter().next()?;
            let block = catch.get_operation().deref(ctx).get_parent_block()?;
            let exit = block.deref(ctx).get_terminator(ctx)?;
            Operation::get_op::<ReturnOp>(exit, ctx)?;
            let n = f.get_entry_block(ctx).deref(ctx).get_argument(0);
            Operation::replace_operand(exit, ctx, 0, n);
            Some(())
        },
    },
    Change {
        name: "callee drops mark before throwing",
        text: programs::AFTER_EFFECT,
        rejection: Rejection::Different,
        apply: |lowered, caller| {
            let calls = operations::<CallOp>(&lowered.ctx, caller);
            let fail = lowered.resolve(calls.get(1)?)?;
            let ctx = &mut lowered.ctx;
            (!operations::<RaiseOp>(ctx, &fail).is_empty()).then_some(())?;
            erase::<CallOp>(ctx, &fail)
        },
    },
    Change {
        name: "caller propagates instead of catching",
        text: programs::CAUGHT,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let caught = operations::<CaughtOp>(ctx, f).pop()?.get_operation();
            let zero = caught.deref(ctx).get_next()?;
            let check = zero.deref(ctx).get_next()?;
            let branch = check.deref(ctx).get_next()?;
            Operation::get_op::<CondBrOp>(branch, ctx)?;
            let landing = branch.deref(ctx).get_successor(0);
            let normal = branch.deref(ctx).get_successor(1);
            let pads = [
                landing,
                landing.deref(ctx).get_succ(ctx, 0),
                landing.deref(ctx).get_succ(ctx, 1),
            ];
            BrOp::new(ctx, normal, vec![])
                .get_operation()
                .insert_before(ctx, branch);
            for op in [branch, check, zero, caught] {
                Operation::erase(op, ctx);
            }
            for block in pads {
                BasicBlock::drop_all_uses(block, ctx);
            }
            for block in pads {
                BasicBlock::erase(block, ctx);
            }
            Some(())
        },
    },
    Change {
        name: "callee throws another number",
        text: "function fail(a: number, b: number): number {
            if (a > 0) throw b;
            return a;
        }
        export function run(a: number, b: number) {
            try { return fail(a, b); } catch (e) { return e; }
        }",
        rejection: Rejection::Different,
        apply: |lowered, caller| {
            let ctx = &lowered.ctx;
            let fail = lowered.resolve(&operations::<CallOp>(ctx, caller).pop()?)?;
            let raise = operations::<RaiseOp>(ctx, &fail).pop()?.get_operation();
            let thrown = raise.deref(ctx).get_operand(0);
            let other = fail.get_entry_block(ctx).deref(ctx).get_argument(0);
            (other != thrown && other.get_type(ctx) == thrown.get_type(ctx)).then_some(())?;
            Operation::replace_operand(raise, ctx, 0, other);
            Some(())
        },
    },
    Change {
        name: "user throw marked as exit only",
        text: THROWS,
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            perry_mir::set_exit_only(ctx, &operations::<RethrowOp>(ctx, f).pop()?);
            Some(())
        },
    },
    Change {
        name: "exit bypass without its marker",
        text: programs::CAUGHT,
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| {
            let bypass = operations::<RethrowOp>(ctx, f).pop()?.get_operation();
            bypass
                .deref_mut(ctx)
                .attributes
                .0
                .remove(&Identifier::new("perry_exit_only"))?;
            Some(())
        },
    },
    Change {
        name: "return in place of a throw",
        text: THROWS,
        rejection: Rejection::Different,
        apply: |Lowered { ctx, .. }, f| {
            let raise = operations::<RaiseOp>(ctx, f)[0].get_operation();
            let thrown = raise.deref(ctx).get_operand(0);
            let result = ReturnOp::new(ctx, vec![thrown]).get_operation();
            result.insert_before(ctx, raise);
            erase::<RethrowOp>(ctx, f)?;
            erase::<RaiseOp>(ctx, f)?;
            Some(())
        },
    },
    Change {
        name: "pending exception without a throw",
        text: "export function f(n: number): number { return n; }",
        rejection: Rejection::Unsupported,
        apply: |Lowered { ctx, .. }, f| leave_pending(ctx, f),
    },
];
