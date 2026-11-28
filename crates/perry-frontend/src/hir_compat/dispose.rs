use super::{Expr, LocalId, MemberKey, Stmt, member};
use perry_hir::ir::{ClassComputedMember, ClassComputedMemberKind, LogicalOp, Module};
use std::collections::HashMap;

pub(crate) fn dispose_method(member: &ClassComputedMember) -> bool {
    !member.is_static
        && member.kind == ClassComputedMemberKind::Method
        && matches!(member.key_expr, Expr::WellKnownSymbol("dispose"))
}

/// Erase a constant symbol binding only when every read is a computed call key.
pub(crate) fn take_dispose_aliases(module: &mut Module) -> Vec<LocalId> {
    let mut aliases: HashMap<_, isize> = module
        .init
        .iter()
        .filter_map(|stmt| {
            let Stmt::Let {
                id,
                mutable: false,
                init: Some(init),
                ..
            } = stmt
            else {
                return None;
            };
            let left = match init {
                Expr::Logical {
                    op: LogicalOp::Or,
                    left,
                    ..
                } => left.as_ref(),
                expr => expr,
            };
            matches!(left, Expr::WellKnownSymbol("dispose")).then_some((*id, 0))
        })
        .collect();
    if aliases.is_empty() {
        return Vec::new();
    }
    perry_hir::tdz_check::for_each_module_expr(module, &mut |expr| {
        if let Expr::LocalGet(id) = expr
            && let Some(reads) = aliases.get_mut(id)
        {
            *reads += 1;
        }
        if let Some(crate::source::SourceCall {
            callee: crate::source::Callee::Value(callee),
            ..
        }) = crate::source::SourceCall::of(expr)
            && let Some((_, MemberKey::Computed(Expr::LocalGet(id), _))) = member(callee)
            && let Some(reads) = aliases.get_mut(id)
        {
            *reads -= 1;
        }
    });
    let mut keys: Vec<_> = aliases
        .into_iter()
        .filter_map(|(id, other_reads)| (other_reads == 0).then_some(id))
        .collect();
    keys.sort_unstable();
    module
        .init
        .retain(|stmt| !matches!(stmt, Stmt::Let {id,..} if keys.binary_search(id).is_ok()));
    keys
}
