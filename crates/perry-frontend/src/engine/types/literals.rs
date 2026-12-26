//! Literal types and statically decidable JavaScript tests.
use super::{Collection, Layout, ScalarEquality, Ty, TyKind, TypeTable, known, scalar_equality};
use crate::shapes;
use perry_hir::ir::CompareOp;
use perry_mir::{BuiltinHome as Home, CompareKind};
use pliron::context::Context;
use std::collections::HashSet;

pub(crate) fn comparison(op: CompareOp) -> (CompareKind, bool) {
    use CompareKind::*;
    match op {
        CompareOp::Eq => (Eq, false),
        CompareOp::Ne => (Ne, false),
        CompareOp::LooseEq => (Eq, true),
        CompareOp::LooseNe => (Ne, true),
        CompareOp::Lt => (Lt, false),
        CompareOp::Le => (Le, false),
        CompareOp::Gt => (Gt, false),
        CompareOp::Ge => (Ge, false),
    }
}

impl TypeTable {
    pub(crate) fn literal_names<'c>(
        &self,
        ctx: &'c Context,
        alternatives: &[Ty],
    ) -> Option<HashSet<&'c str>> {
        alternatives
            .iter()
            .map(|&ty| match self.kind(ty) {
                TyKind::Literal(name) => Some(name.get(ctx).as_str()),
                _ => None,
            })
            .collect()
    }

    pub(crate) fn number_literal(&mut self, n: f64) -> Ty {
        self.intern_kind(TyKind::NumberLiteral(n.to_bits()))
    }

    pub(crate) fn boolean_literal(&mut self, value: bool) -> Ty {
        self.intern_kind(TyKind::BooleanLiteral(value))
    }

    pub(crate) fn widened(&self, ty: Ty) -> Ty {
        self.kind(ty).widened(ty)
    }

    /// The truthiness (or, with `nullish`, the nullishness) of a literal type. Wider types
    /// stay undecided: an unchecked index or field read may still produce `undefined`.
    pub(crate) fn truth(&self, ctx: &Context, ty: Ty, nullish: bool) -> Option<bool> {
        Some(match self.kind(ty) {
            TyKind::Void | TyKind::Null => nullish,
            TyKind::NumberLiteral(bits) => {
                !nullish && f64::from_bits(bits) != 0.0 && !f64::from_bits(bits).is_nan()
            }
            TyKind::BooleanLiteral(value) => !nullish && value,
            TyKind::Literal(text) => !nullish && !text.get(ctx).is_empty(),
            _ => return None,
        })
    }

    /// The `typeof` tag of one alternative, when its static type decides it. Every built-in
    /// value type, such as `Uint8Array` or `Date`, is an object, except `Error`, which also
    /// carries a caught value of any kind.
    pub(crate) fn typeof_tag(&self, ty: Ty) -> Option<&'static str> {
        let kind = self.kind(ty);
        if let TyKind::Native(_) = kind
            && kind
                .native()
                .is_some_and(|kind| kind != perry_mir::ValueKind::Exception)
        {
            return Some(perry_mir::TypeOf::Object.name());
        }
        Some(kind.known_class()?.type_of().name())
    }

    /// Whether a value of `ty` is an instance of the built-in class `class`, such as `Array`,
    /// `Date` or `Uint8Array`, when every alternative decides it alike: a value of a built-in
    /// type is an instance of its own class only, and a primitive, a function or a plain object
    /// of none. An instance of a source class may extend `class`, which leaves the test open.
    pub(crate) fn instance_test(&self, ty: Ty, class: &str) -> Option<bool> {
        if self
            .alternatives(ty)
            .iter()
            .any(|&alternative| self.caught_reason(alternative).is_some())
        {
            return None;
        }
        if matches!(
            class,
            "NativeCursor" | "Array Iterator" | "Map Iterator" | "Set Iterator"
        ) {
            return Some(
                self.kind(ty)
                    .iterator_view()
                    .is_some_and(|view| class == "NativeCursor" || class == view.brand()),
            );
        }
        let class = Home::class(class).filter(|&home| has_instance_type(home))?;
        self.builtin_test(ty, |home| home == class)
    }

    pub(crate) fn builtin_test(&self, ty: Ty, matches: impl Fn(Home) -> bool) -> Option<bool> {
        known(
            &mut self.alternatives(ty).iter().map(|&t| match self.kind(t) {
                TyKind::Layout(Layout::Array(_) | Layout::Tuple(_)) => {
                    Some(matches(Home::ArrayPrototype))
                }
                TyKind::Regex(_) => Some(matches(Home::RegExpPrototype)),
                _ if self.is_promise_ty(t) => Some(matches(Home::PromisePrototype)),
                TyKind::Layout(Layout::Instance { .. }) => None,
                _ if self.caught_reason(t).is_some() => None,
                kind => {
                    let home = match kind {
                        TyKind::Native(home) => Some(home),
                        TyKind::Layout(Layout::Collection {
                            class: Collection::Native(home),
                            ..
                        }) => Some(home),
                        _ => None,
                    };
                    match home.filter(|&home| has_instance_type(home)) {
                        Some(home) => Some(matches(home)),
                        None => self.typeof_tag(t).map(|_| false),
                    }
                }
            }),
        )
    }

    /// The outcome of comparing two literal types, when both sides are known.
    pub(crate) fn compare_literals(&self, op: CompareOp, left: Ty, right: Ty) -> Option<bool> {
        let (kind, loose) = comparison(op);
        self.common(left, |a| {
            self.common(right, |b| {
                #[cfg(test)]
                PAIRS.update(|n| n + 1);
                use super::{Layout::Function, TyKind::*};
                let equal = match (a, b) {
                    (NumberLiteral(x), NumberLiteral(y)) => {
                        let (x, y) = (f64::from_bits(x), f64::from_bits(y));
                        return Some(kind.accepts(x.partial_cmp(&y)));
                    }
                    _ if !kind.is_equality() => return None,
                    (Void | Null, Void | Null) => loose || a == b,
                    (Null | Void, Layout(Function(_))) | (Layout(Function(_)), Null | Void) => {
                        false
                    }
                    (
                        Literal(_) | NumberLiteral(_) | BooleanLiteral(_),
                        Literal(_) | NumberLiteral(_) | BooleanLiteral(_),
                    ) => match scalar_equality(a.direct(), b.direct(), loose)? {
                        ScalarEquality::SameKind => a == b,
                        ScalarEquality::Unequal => false,
                        ScalarEquality::Numeric => match (a, b) {
                            (BooleanLiteral(v), NumberLiteral(n))
                            | (NumberLiteral(n), BooleanLiteral(v)) => {
                                f64::from(v) == f64::from_bits(n)
                            }
                            _ => return None,
                        },
                    },
                    _ => return None,
                };
                Some(equal == (kind == CompareKind::Eq))
            })
        })
    }

    pub(crate) fn literal(&mut self, ctx: &Context, value: impl Into<String>) -> Ty {
        self.intern_kind(TyKind::Literal(shapes::TypeName::new(ctx, value.into())))
    }
}

#[cfg(test)]
thread_local! { static PAIRS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

#[test]
fn literal_comparison_stops_at_the_decisive_pair() {
    let ctx = Context::new();
    let mut types = TypeTable::new();
    let [a, b, c, d] = ["a", "b", "c", "d"].map(|s| types.literal(&ctx, s));
    let left = types.union(&[a, b]);
    let right = types.union(&[c, d]);
    for (op, other, result, pairs) in [
        (CompareOp::Lt, right, None, 1),
        (CompareOp::Eq, left, None, 2),
        (CompareOp::Eq, right, Some(false), 4),
    ] {
        PAIRS.set(0);
        assert_eq!(types.compare_literals(op, left, other), result);
        assert_eq!(PAIRS.get(), pairs);
    }
}

/// Whether the instances of the built-in class with the prototype `home` have a type of their
/// own.
fn has_instance_type(home: Home) -> bool {
    use Home::{ArrayPrototype, MapPrototype, PromisePrototype, SetPrototype};
    matches!(
        home,
        ArrayPrototype | MapPrototype | SetPrototype | PromisePrototype
    ) || perry_mir::ValueKind::of_home(home)
        .is_some_and(|kind| kind != perry_mir::ValueKind::Exception)
}
