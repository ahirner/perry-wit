use super::{PropertiesId, Ty, TyKind, TypeListId, TypeTable};

/// Holds pool handles so a consumer can intern types between successive pairs.
pub(in crate::engine) struct ChildPairs {
    positions: Positions,
    next: usize,
    tail: Option<(Option<Ty>, Option<Ty>)>,
}

enum Positions {
    Single,
    Fields(PropertiesId, PropertiesId),
    Parameters(PropertiesId, PropertiesId),
    Items(TypeListId, TypeListId),
}

impl ChildPairs {
    pub(in crate::engine) fn new(left: TyKind, right: TyKind) -> Option<Self> {
        use Positions::*;
        let (positions, tail) = match (left, right) {
            (TyKind::Array(a), TyKind::Array(b))
            | (TyKind::Promise(a, _), TyKind::Promise(b, _)) => {
                (Positions::Single, Some((Some(a), Some(b))))
            }
            (TyKind::Object { props: a, index: i }, TyKind::Object { props: b, index: j }) => {
                (Fields(a, b), (i.is_some() || j.is_some()).then_some((i, j)))
            }
            (TyKind::Tuple(a), TyKind::Tuple(b)) => (Items(a, b), None),
            (
                TyKind::Generic { base, args: a },
                TyKind::Generic {
                    base: other,
                    args: b,
                },
            ) if base == other => (Items(a, b), None),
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
            ) => (Parameters(a, b), Some((Some(x), Some(y)))),
            _ => return None,
        };
        Some(Self {
            positions,
            next: 0,
            tail,
        })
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
            Positions::Single => return self.tail.take(),
            Positions::Fields(a, b) => {
                let Some(field) = types.object_slice(a).get(i) else {
                    return self.tail.take();
                };
                let other = types.matching_field(b, i, |name| name == field.name);
                (Some(field.ty), other.map(|p| p.ty))
            }
            Positions::Parameters(a, b) => {
                let param = |id| types.object_slice(id).get(i).map(|p| p.ty);
                (param(a), param(b))
            }
            Positions::Items(a, b) => {
                let item = |id| types.ty_slice(id).get(i).copied();
                (item(a), item(b))
            }
        };
        if pair == (None, None) {
            self.tail.take()
        } else {
            Some(pair)
        }
    }
}

pub(in crate::engine) trait TypeContext {
    fn types(&mut self) -> &mut TypeTable;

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
        let Ok(ty) = self.try_map_children(ty, |types, child| {
            Ok::<_, std::convert::Infallible>(types.dynamic_any(child))
        });
        ty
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
