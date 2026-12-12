use super::{NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeListId, TypeTable};

/// Pool handles let consumers intern types between successive pairs.
pub(in crate::engine) struct ChildPairs {
    positions: Positions,
    next: usize,
}

enum Positions {
    Single(Ty, Ty),
    Fields(FieldPairs, (Option<Ty>, Option<Ty>)),
    Parameters(PropertiesId, PropertiesId, (Ty, Ty)),
    Items(TypeListId, TypeListId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::engine) enum Slot {
    Property(usize, NameId),
    Item(usize),
    Terminal,
}

impl ChildPairs {
    pub(in crate::engine) fn new(left: TyKind, right: TyKind) -> Option<Self> {
        use Positions::*;
        let positions = match (left, right) {
            (TyKind::Array(a), TyKind::Array(b))
            | (TyKind::Promise(a, _), TyKind::Promise(b, _)) => Single(a, b),
            (TyKind::Object { props: a, index: i }, TyKind::Object { props: b, index: j }) => {
                Fields(Self::fields(a, b), (i, j))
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

    /// Named fields in declaration order, retaining the flags on both sides.
    pub(in crate::engine) fn fields(left: PropertiesId, right: PropertiesId) -> FieldPairs {
        FieldPairs {
            left,
            right,
            next: 0,
        }
    }

    fn project(&self, types: &TypeTable, slot: Slot) -> Option<Ty> {
        match (&self.positions, slot) {
            (Positions::Fields(fields, _), Slot::Property(i, name)) => {
                fields.lookup(types, i, name).map(|p| p.ty)
            }
            (Positions::Parameters(_, params, _), Slot::Property(i, _)) => {
                types.object_slice(*params).get(i).map(|p| p.ty)
            }
            (Positions::Items(_, items), Slot::Item(i)) => types.ty_slice(*items).get(i).copied(),
            (Positions::Fields(_, (_, index)), Slot::Terminal) => *index,
            (Positions::Single(_, ty) | Positions::Parameters(_, _, (_, ty)), Slot::Terminal) => {
                Some(*ty)
            }
            _ => None,
        }
    }

    /// Rebuild only positions of the left type. Look up both inputs by slot,
    /// so extra fields and parameters on either side cannot shift later matches.
    pub(in crate::engine) fn map_left<C: TypeContext>(
        self,
        ctx: &mut C,
        left: Ty,
        previous: Option<Self>,
        mut map: impl FnMut(&mut C, Ty, Ty, Option<Ty>) -> Ty,
    ) -> Ty {
        let Ok(mapped) = try_map_slots(ctx, left, |ctx, slot, child| {
            let Some(other) = self.project(ctx.types(), slot) else {
                return Ok(child);
            };
            let prior = previous.as_ref().and_then(|p| p.project(ctx.types(), slot));
            Ok::<_, std::convert::Infallible>(map(ctx, child, other, prior))
        });
        mapped
    }

    /// A right-only field remains visible before the index. Results follow both parameter lists.
    pub(in crate::engine) fn next(
        &mut self,
        types: &TypeTable,
    ) -> Option<(Option<Ty>, Option<Ty>)> {
        let i = self.next;
        self.next += 1;
        let pair = match &mut self.positions {
            Positions::Single(a, b) => return (i == 0).then_some((Some(*a), Some(*b))),
            Positions::Fields(fields, index) => {
                if let Some((a, b)) = fields.next(types) {
                    (a.map(|p| p.ty), b.map(|p| p.ty))
                } else {
                    std::mem::take(index)
                }
            }
            Positions::Parameters(a, b, (x, y)) => {
                let (a, b) = (types.object_slice(*a), types.object_slice(*b));
                if i == a.len().max(b.len()) {
                    (Some(*x), Some(*y))
                } else {
                    (a.get(i).map(|p| p.ty), b.get(i).map(|p| p.ty))
                }
            }
            Positions::Items(a, b) => {
                let item = |id| types.ty_slice(id).get(i).copied();
                (item(*a), item(*b))
            }
        };
        (pair != (None, None)).then_some(pair)
    }
}

pub(in crate::engine) struct FieldPairs {
    left: PropertiesId,
    right: PropertiesId,
    next: usize,
}

impl FieldPairs {
    fn lookup(&self, types: &TypeTable, i: usize, name: NameId) -> Option<ObjectProp> {
        types.matching_field(self.right, i, |n| n == name).copied()
    }

    pub(in crate::engine) fn next_left(
        &mut self,
        types: &TypeTable,
    ) -> Option<(ObjectProp, Option<ObjectProp>)> {
        let i = self.next;
        let field = *types.object_slice(self.left).get(i)?;
        self.next += 1;
        Some((field, self.lookup(types, i, field.name)))
    }

    fn next(&mut self, types: &TypeTable) -> Option<(Option<ObjectProp>, Option<ObjectProp>)> {
        if let Some((left, right)) = self.next_left(types) {
            return Some((Some(left), right));
        }
        let count = types.object_slice(self.left).len();
        while let Some(&field) = types.object_slice(self.right).get(self.next - count) {
            let i = self.next - count;
            self.next += 1;
            if types
                .matching_field(self.left, i, |n| n == field.name)
                .is_none()
            {
                return Some((None, Some(field)));
            }
        }
        None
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
        try_map_slots(self, ty, |ctx, _, child| map(ctx, child))
    }
}

pub(in crate::engine) fn try_map_slots<C: TypeContext + ?Sized, E>(
    ctx: &mut C,
    ty: Ty,
    mut map: impl FnMut(&mut C, Slot, Ty) -> Result<Ty, E>,
) -> Result<Ty, E> {
    let original = ctx.types().kind(ty);
    let mut kind = original;
    if let TyKind::Object { props, .. } | TyKind::Signature { params: props, .. } = &mut kind {
        let mut fields = ctx.types().object_slice(*props).to_vec();
        for (i, field) in fields.iter_mut().enumerate() {
            field.ty = map(ctx, Slot::Property(i, field.name), field.ty)?;
        }
        *props = ctx.types().intern_properties(&fields);
    }
    match &mut kind {
        TyKind::Array(inner)
        | TyKind::Promise(inner, _)
        | TyKind::Signature { result: inner, .. } => *inner = map(ctx, Slot::Terminal, *inner)?,
        TyKind::Object {
            index: Some(index), ..
        } => *index = map(ctx, Slot::Terminal, *index)?,
        TyKind::Tuple(span) | TyKind::Union(span) | TyKind::Generic { args: span, .. } => {
            let mut items = ctx.types().ty_slice(*span).to_vec();
            for (i, item) in items.iter_mut().enumerate() {
                *item = map(ctx, Slot::Item(i), *item)?;
            }
            let types = ctx.types();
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
    } else if let Some(loc) = ctx.types().meta[ty].layout {
        ctx.types().intern(super::TypeKey::Layout(kind, loc))
    } else {
        ctx.types().intern_kind(kind)
    })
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

    let declared = types.intern_kind(short);
    let source = ChildPairs::new(short, long).expect("two signatures");
    let prior = ChildPairs::new(short, short);
    let mapped = source.map_left(&mut types, declared, prior, |_, left, right, previous| {
        assert_eq!(previous, Some(left));
        right
    });
    assert!(
        types
            .children(types.kind(mapped))
            .eq([Ty::NUMBER, Ty::STRING])
    );
}

#[test]
fn record_pairs_match_names_and_keep_unmatched_fields_separate_from_indexes() {
    let mut types = TypeTable::new();
    let id = types.property("id", Ty::NUMBER, false);
    let label = types.property("label", Ty::STRING, true);
    let extra = types.property("extra", Ty::BOOLEAN, false);
    let left = types.object(&[id, label], None);
    let right = types.object(&[label, id], None);
    assert!(types.same_shape(left, right, false));
    assert_eq!(types.join(left, right), left);
    let more = types.object(&[extra, label, id], None);
    assert!(!types.same_shape(left, more, true));
    let mut required = label;
    required.optional = false;
    let required = types.object(&[required, id], None);
    assert!(!types.same_shape(left, required, true));

    let a = types.object(&[id, label], Some(Ty::INT32));
    let b = types.object(&[extra, id], Some(Ty::DYNAMIC));
    let mut pairs = ChildPairs::new(types.kind(a), types.kind(b)).expect("two records");
    assert!(std::iter::from_fn(|| pairs.next(&types)).eq([
        (Some(Ty::NUMBER), Some(Ty::NUMBER)),
        (Some(Ty::STRING), None),
        (None, Some(Ty::BOOLEAN)),
        (Some(Ty::INT32), Some(Ty::DYNAMIC))
    ]));
}
