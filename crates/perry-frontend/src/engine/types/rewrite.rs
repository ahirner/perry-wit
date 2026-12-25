use super::{NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable};

/// Pool handles let consumers intern types between successive pairs.
pub(in crate::engine) struct ChildPairs<T = TyKind> {
    left: T,
    right: T,
    next: usize,
}

#[derive(Clone, Copy)]
pub(in crate::engine) enum Slot {
    Property(usize, NameId),
    Item(usize),
    Terminal,
}

impl TyKind {
    pub(super) fn components(self, types: &TypeTable) -> (&[Ty], &[ObjectProp], Option<Ty>) {
        match self {
            Self::Array(ty) | Self::Caught(ty) | Self::Promise(ty, _) => (&[], &[], Some(ty)),
            Self::Object { props, index } => (&[], types.object_slice(props), index),
            Self::Signature { params, result, .. } => {
                (&[], types.object_slice(params), Some(result))
            }
            Self::Tuple(id) | Self::Union(id) | Self::Generic { args: id, .. } => {
                (types.ty_slice(id), &[], None)
            }
            _ => (&[], &[], None),
        }
    }

    fn at(self, types: &TypeTable, slot: Slot) -> Option<Ty> {
        use Slot::*;
        let (items, props, last) = self.components(types);
        match slot {
            Property(i, name) if matches!(self, Self::Object { .. }) => {
                Some(props[super::records::field_index(props, i, name)?].ty)
            }
            Property(i, _) => Some(props.get(i)?.ty),
            Item(i) => items.get(i).copied(),
            Terminal => last,
        }
    }
}

impl ChildPairs {
    pub(in crate::engine) fn new(left: TyKind, right: TyKind) -> Option<Self> {
        use crate::engine::types::TyKind::*;
        match (left, right) {
            (Array(_), Array(_))
            | (Promise(..), Promise(..))
            | (Object { .. }, Object { .. })
            | (Tuple(_), Tuple(_))
            | (Signature { .. }, Signature { .. }) => {}
            (Generic { base: a, .. }, Generic { base: b, .. }) if a == b => {}
            _ => return None,
        }
        Some(Self {
            left,
            right,
            next: 0,
        })
    }

    pub(in crate::engine) fn next_match(&mut self, types: &TypeTable) -> Option<(Ty, Ty)> {
        let (items, props, last) = self.left.components(types);
        let (others, params, tail) = self.right.components(types);
        let n = if matches!(self.left, TyKind::Signature { .. }) {
            props.len().min(params.len())
        } else {
            props.len()
        };
        loop {
            let i = self.next;
            self.next += 1;
            if let Some(item) = items.get(i) {
                return Some((*item, *others.get(i)?));
            }
            if i >= n {
                return if i == n { last.zip(tail) } else { None };
            }
            let p = props[i];
            if let Some(other) = self.right.at(types, Slot::Property(i, p.name)) {
                return Some((p.ty, other));
            }
        }
    }

    /// Named fields in declaration order, retaining the flags on both sides.
    pub(in crate::engine) fn fields(
        left: PropertiesId,
        right: PropertiesId,
    ) -> ChildPairs<PropertiesId> {
        ChildPairs {
            left,
            right,
            next: 0,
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
            let Some(other) = self.right.at(ctx.types(), slot) else {
                return Ok(child);
            };
            let prior = previous
                .as_ref()
                .and_then(|p| p.right.at(ctx.types(), slot));
            Ok::<_, std::convert::Infallible>(map(ctx, child, other, prior))
        });
        mapped
    }
}

impl ChildPairs<PropertiesId> {
    pub(in crate::engine) fn next_left(
        &mut self,
        types: &TypeTable,
    ) -> Option<(ObjectProp, Option<ObjectProp>)> {
        let i = self.next;
        let field = *types.object_slice(self.left).get(i)?;
        self.next += 1;
        Some((
            field,
            types
                .matching_field(self.right, i, field.name)
                .map(|(_, f)| *f),
        ))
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
            *span = types.members.intern(items.as_slice());
        }
        _ => {}
    }
    Ok(ctx.types().rebuild(ty, original, kind))
}

impl TypeTable {
    pub(super) fn rebuild(&mut self, ty: Ty, original: TyKind, kind: TyKind) -> Ty {
        if original == kind {
            ty
        } else if let Some(loc) = self.entries[ty].layout {
            self.intern(super::TypeKey::Layout(kind, loc))
        } else {
            self.intern_kind(kind)
        }
    }
}

impl TypeContext for TypeTable {
    fn types(&mut self) -> &mut TypeTable {
        self
    }
}

impl TypeTable {
    pub(in crate::engine) fn paired_slots(
        &self,
        left: TyKind,
        right: TyKind,
    ) -> Option<ChildPairs> {
        let (a, b) = match (left, right) {
            (TyKind::Object { props: a, .. }, TyKind::Object { props: b, .. }) => (a, b),
            (TyKind::Generic { .. }, _) => return ChildPairs::new(left, right),
            _ => return self.paired_tuples(left, right),
        };
        let (fields, others) = (self.object_slice(a), self.object_slice(b));
        let same = fields.len() == others.len()
            && (fields.iter().enumerate())
                .all(|(i, field)| self.matching_field(b, i, field.name).is_some());
        same.then(|| ChildPairs::new(left, right)).flatten()
    }

    /// Whether two layouts can describe one object. They need the same slots, and no slot can
    /// hold literals that exclude each other, as the tags of two union arms do.
    pub(in crate::engine) fn describe_one_object(&self, left: TyKind, right: TyKind) -> bool {
        let Some(mut slots) = self.paired_slots(left, right) else {
            return false;
        };
        while let Some((left, right)) = slots.next_match(self) {
            let [left, right] = [&left, &right].map(|ty| self.alternatives(ty));
            let literal = |ty: &Ty| {
                matches!(
                    self.kind(*ty),
                    TyKind::Literal(_) | TyKind::NumberLiteral(_) | TyKind::BooleanLiteral(_)
                )
            };
            if left.iter().chain(right).all(literal) && !left.iter().any(|ty| right.contains(ty)) {
                return false;
            }
        }
        true
    }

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

    pub(super) fn dynamic_any(&mut self, ty: Ty) -> Ty {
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
    assert_eq!(pairs.next_match(&types), Some((Ty::STRING, Ty::VOID)));
    assert_eq!(pairs.next_match(&types), None);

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
    let missing_label = types.property("label", Ty::NULL, true);
    let missing_id = types.property("id", Ty::NULL, false);
    let a = types.object(&[id, missing_label], None);
    let b = types.object(&[label, missing_id], None);
    for (first, second) in [(a, b), (b, a)] {
        let joined = types.join(first, second);
        let props = types.closed_record(joined).unwrap();
        let fields = types.object_slice(props);
        for expected in [label, id] {
            let actual = fields.iter().find(|f| f.name == expected.name).unwrap();
            assert_eq!(actual.optional, expected.optional);
            let cases = types.alternatives(&actual.ty);
            assert!(
                cases.contains(&expected.ty),
                "lost present field {expected:?} in {cases:?}"
            );
            assert!(cases.contains(&Ty::NULL), "lost absent field in {cases:?}");
        }
    }

    let more = types.object(&[extra, label, id], None);
    assert!(!types.same_shape(left, more, true));
    let mut required = label;
    required.optional = false;
    let required = types.object(&[required, id], None);
    assert!(!types.same_shape(left, required, true));

    let a = types.object(&[id, label], Some(Ty::INT32));
    let b = types.object(&[extra, id], Some(Ty::DYNAMIC));
    let mut pairs = ChildPairs::new(types.kind(a), types.kind(b)).expect("two records");
    assert!(
        std::iter::from_fn(|| pairs.next_match(&types))
            .eq([(Ty::NUMBER, Ty::NUMBER), (Ty::INT32, Ty::DYNAMIC)])
    );
    let projection = ChildPairs::new(types.kind(a), types.kind(b)).unwrap();
    let mapped = projection.map_left(&mut types, a, None, |_, _, other, _| other);
    assert_eq!(mapped, types.object(&[id, label], Some(Ty::DYNAMIC)));
}
