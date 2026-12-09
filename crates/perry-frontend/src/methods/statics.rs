//! Static built-ins selected on the upstream global receiver.
use crate::engine::types::{NameId, TypeTable};
use crate::hir_compat::{MemberKey, member};
use perry_hir::ir::Expr;
use perry_mir::Combinator;

#[derive(Clone, Copy, Debug)]
pub(crate) enum StaticMethod {
    PerformanceNow,
    Resolve,
    Reject,
    Combine(Combinator),
    Unsupported(NameId),
}

impl StaticMethod {
    pub(crate) fn select(expr: &Expr, types: &mut TypeTable) -> Option<Self> {
        let Expr::Call { callee, .. } = expr else {
            return None;
        };
        let (object, MemberKey::Named(method, _)) = member(callee)? else {
            return None;
        };
        let (parent, MemberKey::Named(class, _)) = member(object)? else {
            return None;
        };
        if matches!(parent, Expr::GlobalGet(_)) {
            return Some(match (class, method) {
                ("performance", "now") => Self::PerformanceNow,
                ("Promise", "resolve") => Self::Resolve,
                ("Promise", "reject") => Self::Reject,
                ("Promise", "all") => Self::Combine(Combinator::All),
                ("Promise", "allSettled") => Self::Combine(Combinator::AllSettled),
                ("Promise", "race") => Self::Combine(Combinator::Race),
                ("performance" | "Promise", _) => Self::Unsupported(
                    types.intern_name(&format!("{class}.{method} is not supported yet")),
                ),
                _ => return None,
            });
        }
        let (Expr::GlobalGet(_), MemberKey::Named("Temporal", _)) = member(parent)? else {
            return None;
        };
        // `builtins.ts` rows hold the supported statics (`Callee::of`).
        if crate::engine::boundary::static_function(&format!("Temporal.{class}"), method).is_some()
        {
            return None;
        }
        let message = format!(
            "Temporal.{class}.{method} is not supported; use Instant.from, Instant.fromEpochMilliseconds, PlainDate.from, PlainDate.compare, PlainDateTime.from or Temporal.Now"
        );
        Some(Self::Unsupported(types.intern_name(&message)))
    }
}
