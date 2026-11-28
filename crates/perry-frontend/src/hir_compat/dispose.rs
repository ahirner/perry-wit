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
    // The walk visits parents before children, so it lists a call's key before reaching it.
    let mut keys = Vec::new();
    let mut read = Vec::new();
    perry_hir::tdz_check::for_each_module_expr(module, &mut |expr| {
        if let Some(SourceCall {
            callee: Callee::Value(callee),
            ..
        }) = SourceCall::of(expr)
            && let Some((_, MemberKey::Computed(key @ Expr::LocalGet(_), _))) = member(callee)
        {
            keys.push(std::ptr::from_ref(key));
        } else if let Expr::LocalGet(id) = expr
            && aliases.binary_search(id).is_ok()
            && !keys.contains(&std::ptr::from_ref(expr))
        {
            read.push(*id);
        }
    });
    aliases.retain(|id| !read.contains(id));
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
