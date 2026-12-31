//! Static built-ins selected on the upstream global receiver.
use crate::engine::types::{InstanceId, NameId, Ty, TypeTable};
use crate::hir_compat::{MemberKey, member};
use perry_hir::ir::Expr;
use perry_mir::Combinator;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Adoption {
    Observe,
    Resolve,
    Import,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Settlement<T = InstanceId> {
    Direct(Ty),
    Native(Ty),
    Thenable(T),
}

/// Native combinators consume values or promises. A thenable needs guest iteration.
pub(crate) type CombinatorInput = Settlement<std::convert::Infallible>;

impl CombinatorInput {
    pub(crate) fn element(self) -> Ty {
        match self.value() {
            Ty::NEVER => Ty::VOID,
            value => value,
        }
    }
}

impl From<CombinatorInput> for Settlement {
    fn from(input: CombinatorInput) -> Self {
        match input {
            Settlement::Native(ty) => Self::Native(ty),
            Settlement::Direct(ty) => Self::Direct(ty),
        }
    }
}

impl<T> Settlement<T> {
    pub(crate) fn value(self) -> Ty {
        match self {
            Self::Direct(t) | Self::Native(t) => t,
            Self::Thenable(_) => Ty::DYNAMIC,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum StaticMethod {
    PerformanceNow,
    Resolve(Settlement),
    Reject,
    Combine(Combinator, CombinatorInput),
    Unsupported(NameId),
}

impl StaticMethod {
    pub(crate) fn select(expr: &Expr, types: &mut TypeTable) -> Option<Self> {
        let Expr::Call { callee, args, .. } = expr else {
            return None;
        };
        let (object, MemberKey::Named(method, _)) = member(callee)? else {
            return None;
        };
        let (parent, MemberKey::Named(class, _)) = member(object)? else {
            return None;
        };
        if matches!(parent, Expr::GlobalGet(_)) {
            use crate::engine::boundary::{BuiltinKey, Home, script_member};
            return Some(match (class, method) {
                ("performance", "now") => Self::PerformanceNow,
                ("Promise", "resolve") if args.len() <= 1 => {
                    Self::Resolve(Settlement::Direct(Ty::BOTTOM))
                }
                ("Promise", "reject") if args.len() == 1 => Self::Reject,
                ("Promise", "all") if args.len() == 1 => {
                    Self::Combine(Combinator::All, Settlement::Direct(Ty::BOTTOM))
                }
                ("Promise", "race") if args.len() == 1 => {
                    Self::Combine(Combinator::Race, Settlement::Direct(Ty::BOTTOM))
                }
                ("performance" | "Promise", _)
                    if script_member(Home::statics(class), BuiltinKey::Name(method)).is_none() =>
                {
                    Self::Unsupported(
                        types.intern_name(&format!("{class}.{method} is not supported yet")),
                    )
                }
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
