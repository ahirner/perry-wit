use super::{Expr, LocalId, MemberKey, Stmt, member};
use crate::source::{Callee, SourceCall};
use perry_hir::ir::{ClassComputedMember, ClassComputedMemberKind, LogicalOp, Module};

/// The well-known `Symbol.dispose` key.
pub(crate) fn is_dispose_symbol(expr: &Expr) -> bool {
    matches!(expr, Expr::WellKnownSymbol("dispose"))
}

pub(crate) fn dispose_method(member: &ClassComputedMember) -> bool {
    !member.is_static
        && member.kind == ClassComputedMemberKind::Method
        && is_dispose_symbol(&member.key_expr)
}

/// Erase a constant module binding of `Symbol.dispose` only when every read is a computed call key.
pub(crate) fn take_dispose_aliases(module: &mut Module) -> Vec<LocalId> {
    let mut aliases: Vec<_> = module.init.iter().filter_map(dispose_alias).collect();
    if aliases.is_empty() {
        return aliases;
    }
    aliases.sort_unstable();
    // Every read counts one and every computed call key subtracts one, so zero means the
    // alias is read only as a call key.
    let mut other_reads = vec![0_i32; aliases.len()];
    perry_hir::tdz_check::for_each_module_expr(module, &mut |expr| {
        let (id, delta) = if let Expr::LocalGet(id) = expr {
            (id, 1)
        } else if let Some(SourceCall {
            callee: Callee::Value(callee),
            ..
        }) = SourceCall::of(expr)
            && let Some((_, MemberKey::Computed(Expr::LocalGet(id), _))) = member(callee)
        {
            (id, -1)
        } else {
            return;
        };
        if let Ok(slot) = aliases.binary_search(id)
            && let Some(count) = other_reads.get_mut(slot)
        {
            *count += delta;
        }
    });
    let aliases: Vec<_> = aliases
        .into_iter()
        .zip(other_reads)
        .filter_map(|(id, reads)| (reads == 0).then_some(id))
        .collect();
    module
        .init
        .retain(|stmt| !matches!(stmt, Stmt::Let {id,..} if aliases.binary_search(id).is_ok()));
    aliases
}

/// `const alias = Symbol.dispose`, or `Symbol.dispose || fallback`, which never evaluates the fallback.
fn dispose_alias(stmt: &Stmt) -> Option<LocalId> {
    let Stmt::Let {
        id,
        mutable: false,
        init: Some(init),
        ..
    } = stmt
    else {
        return None;
    };
    let first = match init {
        Expr::Logical {
            op: LogicalOp::Or,
            left,
            ..
        } => left.as_ref(),
        expr => expr,
    };
    is_dispose_symbol(first).then_some(*id)
}
