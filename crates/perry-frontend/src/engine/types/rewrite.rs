use super::{PropertiesId, Ty, TyKind, TypeListId, TypeTable};

/// Holds pool handles so a consumer can intern types between successive pairs.
pub(in crate::engine) struct ChildPairs {
    positions: Positions,
    next: usize,
}

enum Positions {
    Single(Ty, Ty),
    Fields(PropertiesId, PropertiesId, (Option<Ty>, Option<Ty>)),
    Parameters(PropertiesId, PropertiesId, (Ty, Ty)),
    Items(TypeListId, TypeListId),
}

impl ChildPairs {
    pub(in crate::engine) fn new(left: TyKind, right: TyKind) -> Option<Self> {
        use Positions::*;
        let positions = match (left, right) {
            (TyKind::Array(a), TyKind::Array(b))
            | (TyKind::Promise(a, _), TyKind::Promise(b, _)) => Single(a, b),
            (TyKind::Object { props: a, index: i }, TyKind::Object { props: b, index: j }) => {
                Fields(a, b, (i, j))
            }
            (TyKind::Tuple(a), TyKind::Tuple(b)) => Items(a, b),
            (
                TyKind::Generic { base, args: a },
                TyKind::Generic {
                    base: other,
                    args: b,
                },
            ) if base == other => Items(a, b),
            (
                TyKind::Signature {
                    params: a,
                    result: x,
                    ..
                },
                TyKind::Signature {
                    params: b,
                    result: y,
                    ..
                },
            ) => Parameters(a, b, (x, y)),
            _ => return None,
        };
        Some(Self { positions, next: 0 })
    }

    pub(in crate::engine) fn next_match(&mut self, types: &TypeTable) -> Option<(Ty, Ty)> {
        while let Some((left, right)) = self.next(types) {
            if let Some(pair) = left.zip(right) {
                return Some(pair);
            }
        }
        None
    }

    /// Missing positions stay visible. A callable result or record index is always separate.
    pub(in crate::engine) fn next(
        &mut self,
        types: &TypeTable,
    ) -> Option<(Option<Ty>, Option<Ty>)> {
        let i = self.next;
        self.next += 1;
        let pair = match self.positions {
            Positions::Single(a, b) => return (i == 0).then_some((Some(a), Some(b))),
            Positions::Fields(a, b, index) => {
                let fields = types.object_slice(a);
                let Some(field) = fields.get(i) else {
                    return (i == fields.len() && index != (None, None)).then_some(index);
                };
                let other = types.matching_field(b, i, |name| name == field.name);
                (Some(field.ty), other.map(|p| p.ty))
            }
            Positions::Parameters(a, b, (x, y)) => {
                let (a, b) = (types.object_slice(a), types.object_slice(b));
                if i == a.len().max(b.len()) {
                    (Some(x), Some(y))
                } else {
                    (a.get(i).map(|p| p.ty), b.get(i).map(|p| p.ty))
                }
            }
            Positions::Items(a, b) => {
                let item = |id| types.ty_slice(id).get(i).copied();
                (item(a), item(b))
            }
        };
        (pair != (None, None)).then_some(pair)
    }
}

pub(in crate::engine) trait TypeContext {
    fn types(&mut self) -> &mut TypeTable;

    fn map_children(&mut self, ty: Ty, mut map: impl FnMut(&mut Self, Ty) -> Ty) -> Ty {
        let Ok(mapped) = self.try_map_children(ty, |ctx, child| {
            Ok::<_, std::convert::Infallible>(map(ctx, child))
        });
        mapped
    }

    fn try_map_children<E>(
        &mut self,
        ty: Ty,
        mut map: impl FnMut(&mut Self, Ty) -> Result<Ty, E>,
    ) -> Result<Ty, E> {
        let original = self.types().kind(ty);
        let mut kind = original;
        if let TyKind::Object { props, .. } | TyKind::Signature { params: props, .. } = &mut kind {
            let mut fields = self.types().object_slice(*props).to_vec();
            for field in &mut fields {
                field.ty = map(self, field.ty)?;
            }
            *props = self.types().intern_properties(&fields);
        }
        match &mut kind {
            TyKind::Array(inner)
            | TyKind::Promise(inner, _)
            | TyKind::Signature { result: inner, .. } => *inner = map(self, *inner)?,
            TyKind::Object {
                index: Some(index), ..
            } => *index = map(self, *index)?,
            TyKind::Tuple(span) | TyKind::Union(span) | TyKind::Generic { args: span, .. } => {
                let mut items = self.types().ty_slice(*span).to_vec();
                for item in &mut items {
                    *item = map(self, *item)?;
                }
                let types = self.types();
                if items == types.ty_slice(*span) {
                    return Ok(ty);
                }
                if matches!(original, TyKind::Union(_)) {
                    return Ok(types.union(&items));
                }
                *span = TypeListId::intern(&mut types.members, &items);
            }
            _ => {}
        }
        Ok(if original == kind {
            ty
        } else if let Some(loc) = self.types().meta[ty].origin {
            self.types().intern(super::TypeKey::At(kind, loc))
        } else {
            self.types().intern_kind(kind)
        })
    }
}

impl TypeContext for TypeTable {
    fn types(&mut self) -> &mut TypeTable {
        self
    }
}

impl TypeTable {
    pub(in crate::engine) fn paired_tuples(
        &self,
        left: TyKind,
        right: TyKind,
    ) -> Option<ChildPairs> {
        let (TyKind::Tuple(a), TyKind::Tuple(b)) = (left, right) else {
            return None;
        };
        if self.ty_slice(a).len() != self.ty_slice(b).len() {
            return None;
        }
        ChildPairs::new(left, right)
    }

    /// The storage that the explicit annotation `ty` of a local binding names. The solver infers
    /// a bare `any` and the element of a bare `any[]` from what the binding stores; an `any`
    /// anywhere else outside a function type holds any value, as `unknown` does.
    pub(in crate::engine) fn local_annotation(&mut self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Open | TyKind::Array(Ty::OPEN) => ty,
            _ => self.dynamic_any(ty),
        }
    }

    fn dynamic_any(&mut self, ty: Ty) -> Ty {
        if ty == Ty::OPEN {
            return Ty::DYNAMIC;
        }
        if !self.is_open(ty) || matches!(self.kind(ty), TyKind::Signature { .. }) {
            return ty;
        }
        self.map_children(ty, Self::dynamic_any)
    }
}

#[test]
fn unmatched_parameters_never_consume_a_result() {
    let mut types = TypeTable::new();
    let mut signature = |params: &[Ty], result| {
        let params = params
            .iter()
            .map(|&ty| types.property("x", ty, false))
            .collect::<Vec<_>>();
        TyKind::Signature {
            params: types.intern_properties(&params),
            result,
            is_async: false,
            is_generator: false,
        }
    };
    let long = signature(&[Ty::NUMBER, Ty::BOOLEAN], Ty::STRING);
    let short = signature(&[Ty::INT32], Ty::VOID);
    let mut pairs = ChildPairs::new(long, short).expect("two signatures");
    assert_eq!(pairs.next_match(&types), Some((Ty::NUMBER, Ty::INT32)));
    assert_eq!(pairs.next(&types), Some((Some(Ty::BOOLEAN), None)));
    assert_eq!(pairs.next_match(&types), Some((Ty::STRING, Ty::VOID)));
    assert_eq!(pairs.next(&types), None);
}
