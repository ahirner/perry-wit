//! Literal types and statically decidable JavaScript tests.
use super::{Ty, TyKind, TypeTable};
use crate::shapes;
use pliron::context::Context;

impl Ty {
    /// The type a `typeof` guard with the primitive `tag` proves for a dynamic read; another
    /// type stays as it is.
    pub(crate) fn guarded(self, tag: Option<&str>) -> Ty {
        match (self, tag) {
            (Ty::DYNAMIC, Some("string")) => Ty::STRING,
            (Ty::DYNAMIC, Some("number")) => Ty::NUMBER,
            (Ty::DYNAMIC, Some("boolean")) => Ty::BOOLEAN,
            (Ty::DYNAMIC, Some("bigint")) => Ty::BIGINT,
            _ => self,
        }
    }
}

impl TypeTable {
    pub(crate) fn number_literal(&mut self, n: f64) -> Ty {
        self.intern_kind(TyKind::NumberLiteral(n.to_bits()))
    }

    pub(crate) fn boolean_literal(&mut self, value: bool) -> Ty {
        self.intern_kind(TyKind::BooleanLiteral(value))
    }

    pub(crate) fn widened(&self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Literal(_) => Ty::STRING,
            TyKind::NumberLiteral(_) => Ty::NUMBER,
            TyKind::BooleanLiteral(_) => Ty::BOOLEAN,
            _ => ty,
        }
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

    /// Whether `ty` has alternatives, none of them `null`, `undefined` or of unknown `typeof`.
    pub(crate) fn never_absent(&self, ctx: &Context, ty: Ty) -> bool {
        let alternatives = self.alternatives(&ty);
        !alternatives.is_empty()
            && alternatives.iter().all(|&alternative| {
                alternative != Ty::NULL
                    && self
                        .typeof_tag(ctx, alternative)
                        .is_some_and(|tag| tag != "undefined")
            })
    }

    /// The `typeof` tag of one alternative, when its static type decides it. Every built-in
    /// value type, such as `Uint8Array` or `Date`, is an object, except `Error`, which also
    /// carries a caught value of any kind.
    fn typeof_tag(&self, ctx: &Context, ty: Ty) -> Option<&'static str> {
        Some(match self.kind(self.widened(ty)) {
            TyKind::Number | TyKind::Int32 | TyKind::Integer(_) => "number",
            TyKind::String => "string",
            TyKind::Boolean => "boolean",
            TyKind::BigInt => "bigint",
            TyKind::Symbol => "symbol",
            TyKind::ClassConstructor(_) | TyKind::Func(_) => "function",
            TyKind::Void => "undefined",
            TyKind::Cell { kind, .. } if kind.is_array() => "object",
            TyKind::Null
            | TyKind::Object { .. }
            | TyKind::Array(_)
            | TyKind::Tuple(_)
            | TyKind::ClassInst(_)
            | TyKind::Regex(_) => "object",
            TyKind::Named(name)
                if perry_mir::ValueKind::builtin(name.get(ctx))
                    .is_some_and(|kind| kind != perry_mir::ValueKind::Exception) =>
            {
                "object"
            }
            _ => return None,
        })
    }

    /// `typeof` of a value of `ty`: the union of its possible tags as literal types, so a
    /// specialized instance can decide kind tests, or `string` when a tag is unknown.
    pub(crate) fn typeof_result(&mut self, ctx: &Context, ty: Ty) -> Ty {
        let tags: Option<Vec<&'static str>> = self
            .alternatives(&ty)
            .iter()
            .map(|&alternative| self.typeof_tag(ctx, alternative))
            .collect();
        match tags {
            Some(tags) if !tags.is_empty() => tags.into_iter().fold(Ty::BOTTOM, |result, tag| {
                let tag = self.literal(ctx, tag);
                self.join(result, tag)
            }),
            _ => Ty::STRING,
        }
    }

    /// The alternatives of the union `ty` whose `typeof` tag passes every guard, given as a tag
    /// and whether the test held, as TypeScript narrows. An alternative whose static type
    /// leaves its tag open stays.
    pub(crate) fn typeof_narrowed<'g>(
        &mut self,
        ctx: &Context,
        ty: Ty,
        guards: impl Iterator<Item = (&'g str, bool)> + Clone,
    ) -> Ty {
        let TyKind::Union(span) = self.kind(ty) else {
            return ty;
        };
        let kept: Vec<Ty> = (self.ty_slice(span).iter().copied())
            .filter(|&member| {
                self.typeof_tag(ctx, member)
                    .is_none_or(|tag| guards.clone().all(|(guard, equal)| (tag == guard) == equal))
            })
            .collect();
        self.union(&kept)
    }

    /// Whether a value of `ty` is an instance of the built-in class `class`, such as `Array`,
    /// `Date` or `Uint8Array`, when every alternative decides it alike: a value of a built-in
    /// type is an instance of its own class only, and a primitive, a function or a plain object
    /// of none. An instance of a source class may extend `class`, which leaves the test open.
    pub(crate) fn instance_test(&self, ctx: &Context, ty: Ty, class: &str) -> Option<bool> {
        if self
            .alternatives(&ty)
            .iter()
            .any(|&alternative| self.caught_reason(alternative).is_some())
        {
            return None;
        }
        if matches!(
            class,
            "NativeCursor" | "Array Iterator" | "Map Iterator" | "Set Iterator"
        ) {
            return Some(self.alternatives(&ty).iter().all(|&alternative| {
                self.kind(alternative).nominal().is_some_and(|(name, _)| {
                    let name = name.get(ctx);
                    let family =
                        if crate::collections::IteratorMethod::from_array_name(name).is_some() {
                            "Array Iterator"
                        } else if let Some(view) =
                            crate::collections::CollectionViewKind::from_type_name(name)
                        {
                            match view.source() {
                                crate::source::CollectionKind::Map => "Map Iterator",
                                crate::source::CollectionKind::Set => "Set Iterator",
                            }
                        } else {
                            return false;
                        };
                    class == "NativeCursor" || class == family
                })
            }));
        }
        if !builtin_class(class) {
            return None;
        }
        let mut answers = self.alternatives(&ty).iter().map(|&t| match self.kind(t) {
            TyKind::Array(_) | TyKind::Tuple(_) => Some(class == "Array"),
            TyKind::Cell { kind, .. } if kind.is_array() => Some(class == "Array"),
            TyKind::Regex(_) => Some(class == "RegExp"),
            TyKind::ClassInst(_) => None,
            kind => match kind.nominal() {
                Some((name, _)) if builtin_class(name.get(ctx)) => Some(name.get(ctx) == class),
                _ => self.typeof_tag(ctx, t).map(|_| false),
            },
        });
        let first = answers.next()??;
        answers.all(|answer| answer == Some(first)).then_some(first)
    }

    /// The outcome of comparing two literal types, when both sides are known.
    pub(crate) fn compare_literals(
        &self,
        op: perry_hir::ir::CompareOp,
        left: Ty,
        right: Ty,
    ) -> Option<bool> {
        use perry_hir::ir::CompareOp::*;
        let numbers = || match (self.kind(left), self.kind(right)) {
            (TyKind::NumberLiteral(a), TyKind::NumberLiteral(b)) => {
                Some((f64::from_bits(a), f64::from_bits(b)))
            }
            _ => None,
        };
        match op {
            Eq | LooseEq | Ne | LooseNe => self
                .literal_sets_equal(left, right, matches!(op, LooseEq | LooseNe))
                .map(|equal| equal == matches!(op, Eq | LooseEq)),
            Lt => numbers().map(|(a, b)| a < b),
            Le => numbers().map(|(a, b)| a <= b),
            Gt => numbers().map(|(a, b)| a > b),
            Ge => numbers().map(|(a, b)| a >= b),
        }
    }

    /// Equality of literal types or unions of literal types, when it is decided: no pair
    /// can be equal, or both sides are the same single literal.
    fn literal_sets_equal(&self, left: Ty, right: Ty, loose: bool) -> Option<bool> {
        let (lefts, rights) = (self.alternatives(&left), self.alternatives(&right));
        let mut equal = false;
        for &l in lefts {
            for &r in rights {
                equal |=
                    (loose && matches!(l, Ty::NULL | Ty::VOID) && matches!(r, Ty::NULL | Ty::VOID))
                        || self.literal_equal(l, r)?;
            }
        }
        match (equal, lefts, rights) {
            (false, _, _) => Some(false),
            (true, [_], [_]) => Some(true),
            _ => None,
        }
    }

    fn literal_equal(&self, left: Ty, right: Ty) -> Option<bool> {
        Some(match (self.kind(left), self.kind(right)) {
            (TyKind::Void | TyKind::Null, TyKind::Void | TyKind::Null) => left == right,
            (TyKind::Null | TyKind::Void, TyKind::Func(_))
            | (TyKind::Func(_), TyKind::Null | TyKind::Void) => false,
            (TyKind::NumberLiteral(a), TyKind::NumberLiteral(b)) => {
                f64::from_bits(a) == f64::from_bits(b)
            }
            (TyKind::BooleanLiteral(a), TyKind::BooleanLiteral(b)) => a == b,
            (TyKind::Literal(a), TyKind::Literal(b)) => a == b,
            _ => return None,
        })
    }

    pub(crate) fn literal(&mut self, ctx: &Context, value: &str) -> Ty {
        self.intern_kind(TyKind::Literal(shapes::TypeName::new(ctx, value.into())))
    }
}

/// Whether `name` is a built-in class whose instances have a type of their own.
fn builtin_class(name: &str) -> bool {
    matches!(name, "Array" | "Map" | "Set" | "RegExp")
        || perry_mir::ValueKind::builtin(name)
            .is_some_and(|kind| kind != perry_mir::ValueKind::Exception)
}
