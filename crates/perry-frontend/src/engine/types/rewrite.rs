use super::{Callee, Layout, NameId, ObjectProp, PropertiesId, Ty, TyKind, TypeTable};

/// Pool handles let consumers intern types between successive pairs.
pub(in crate::engine) struct ChildPairs<T = Layout> {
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

type Components<'a> = (&'a [Ty], &'a [ObjectProp], Option<Ty>);

impl TyKind {
    pub(super) fn components(self, types: &TypeTable) -> Components<'_> {
        match self {
            Self::Layout(layout) => layout.components(types),
            Self::Union(id) => (types.ty_slice(id), &[], None),
            Self::Caught(ty) => (&[], &[], Some(ty)),
            _ => (&[], &[], None),
        }
    }
}

impl Layout {
    fn components(self, types: &TypeTable) -> Components<'_> {
        match self {
            Self::Array(ty) | Self::Promise(ty, _) => (&[], &[], Some(ty)),
            Self::Object { props, index } => (&[], types.object_slice(props), index),
            Self::Instance { fields, .. } => (&[], types.object_slice(fields), None),
            Self::Function(Callee::Declared { params, result, .. }) => {
                (&[], types.object_slice(params), Some(result))
            }
            Self::Function(_) => (&[], &[], None),
            Self::Tuple(id) | Self::Collection { slots: id, .. } => (types.ty_slice(id), &[], None),
        }
    }

    fn at(self, types: &TypeTable, slot: Slot) -> Option<Ty> {
        use Slot::*;
        let (items, props, last) = self.components(types);
        match slot {
            Property(i, name) if !matches!(self, Self::Function(_)) => {
                Some(props[super::records::field_index(props, i, name)?].ty)
            }
            Property(i, _) => Some(props.get(i)?.ty),
            Item(i) => items.get(i).copied(),
            Terminal => last,
        }
    }
}

impl ChildPairs {
    pub(in crate::engine) fn new(left: Layout, right: Layout) -> Option<Self> {
        use Layout::*;
        match (left, right) {
            (Array(_), Array(_))
            | (Promise(..), Promise(..))
            | (Object { .. }, Object { .. })
            | (Tuple(_), Tuple(_))
            | (Function(Callee::Declared { .. }), Function(Callee::Declared { .. })) => {}
            (Collection { class: a, .. }, Collection { class: b, .. }) if a == b => {}
            (Instance { class: a, .. }, Instance { class: b, .. }) if a == b => {}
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
        let n = if matches!(self.left, Layout::Function(_)) {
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
        Ok(match self.types().form(ty) {
            TyKind::Union(span) => {
                let mut members = self.types().ty_slice(span).to_vec();
                for member in &mut members {
                    *member = map(self, *member)?;
                }
                let types = self.types();
                if members == types.ty_slice(span) {
                    ty
                } else {
                    types.union(&members)
                }
            }
            TyKind::Layout(layout) => {
                let mapped = try_map_slots(self, layout, |ctx, _, child| map(ctx, child))?;
                if mapped == layout {
                    ty
                } else {
                    self.types().describe(mapped)
                }
            }
            _ => ty,
        })
    }

    fn map_layout(&mut self, layout: Layout, mut map: impl FnMut(&mut Self, Ty) -> Ty) -> Layout {
        self.map_slots(layout, None, |ctx, slot, _| map(ctx, slot))
    }

    /// Map each slot of `layout` along with the slot of `other` in the same place.
    fn map_slots(
        &mut self,
        layout: Layout,
        other: Option<Layout>,
        mut map: impl FnMut(&mut Self, Ty, Option<Ty>) -> Ty,
    ) -> Layout {
        let Ok(mapped) = try_map_slots(self, layout, |ctx, slot, child| {
            let peer = other.and_then(|other| other.at(ctx.types(), slot));
            Ok::<_, std::convert::Infallible>(map(ctx, child, peer))
        });
        mapped
    }

    /// Store what `map` makes of each slot of an object. Returns whether a slot changed.
    fn map_object(&mut self, object: Ty, map: impl FnMut(&mut Self, Ty) -> Ty) -> bool {
        let Some(layout) = self.types().layout(object) else {
            return false;
        };
        let mapped = self.map_layout(layout, map);
        if mapped != layout {
            self.types().store(object, mapped);
        }
        mapped != layout
    }
}

fn try_map_slots<C: TypeContext + ?Sized, E>(
    ctx: &mut C,
    mut layout: Layout,
    mut map: impl FnMut(&mut C, Slot, Ty) -> Result<Ty, E>,
) -> Result<Layout, E> {
    if let Layout::Object { props, .. }
    | Layout::Instance { fields: props, .. }
    | Layout::Function(Callee::Declared { params: props, .. }) = &mut layout
    {
        let mut fields = ctx.types().object_slice(*props).to_vec();
        for (i, field) in fields.iter_mut().enumerate() {
            field.ty = map(ctx, Slot::Property(i, field.name), field.ty)?;
        }
        *props = ctx.types().intern_properties(&fields);
    }
    match &mut layout {
        Layout::Array(slot)
        | Layout::Promise(slot, _)
        | Layout::Function(Callee::Declared { result: slot, .. })
        | Layout::Object {
            index: Some(slot), ..
        } => *slot = map(ctx, Slot::Terminal, *slot)?,
        Layout::Tuple(span) | Layout::Collection { slots: span, .. } => {
            let mut items = ctx.types().ty_slice(*span).to_vec();
            for (i, item) in items.iter_mut().enumerate() {
                *item = map(ctx, Slot::Item(i), *item)?;
            }
            *span = ctx.types().type_list(&items);
        }
        _ => {}
    }
    Ok(layout)
}

impl TypeContext for TypeTable {
    fn types(&mut self) -> &mut TypeTable {
        self
    }
}

impl TypeTable {
    /// The storage that the explicit annotation `ty` of a local binding names. The solver infers
    /// a bare `any` and the element of a bare `any[]` from what the binding stores; an `any`
    /// anywhere else outside a function type holds any value, as `unknown` does.
    pub(in crate::engine) fn local_annotation(&mut self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Open | TyKind::Layout(Layout::Array(Ty::OPEN)) => ty,
            _ => self.dynamic_any(ty),
        }
    }

    /// An explicit type argument, whose `any` holds any value.
    pub(in crate::engine) fn dynamic_any(&mut self, ty: Ty) -> Ty {
        if ty == Ty::OPEN {
            return Ty::DYNAMIC;
        }
        if !self.is_open(ty)
            || matches!(
                self.layout(ty),
                Some(Layout::Function(Callee::Declared { .. }))
            )
        {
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
        Layout::Function(Callee::Declared {
            params: types.intern_properties(&params),
            result,
            is_async: false,
            is_generator: false,
        })
    };
    let long = signature(&[Ty::NUMBER, Ty::BOOLEAN], Ty::STRING);
    let short = signature(&[Ty::INT32], Ty::VOID);
    let mut pairs = ChildPairs::new(long, short).expect("two signatures");
    assert_eq!(pairs.next_match(&types), Some((Ty::NUMBER, Ty::INT32)));
    assert_eq!(pairs.next_match(&types), Some((Ty::STRING, Ty::VOID)));
    assert_eq!(pairs.next_match(&types), None);

    let mapped = types.map_slots(short, Some(long), |_, slot, peer| peer.unwrap_or(slot));
    assert!(types.children(mapped).eq([Ty::NUMBER, Ty::STRING]));
}

#[test]
fn record_pairs_match_names_and_keep_unmatched_fields_separate_from_indexes() {
    let mut types = TypeTable::new();
    let id = types.property("id", Ty::NUMBER, false);
    let label = types.property("label", Ty::STRING, true);
    let extra = types.property("extra", Ty::BOOLEAN, false);
    let left = types.object(&[id, label], None);
    let right = types.object(&[label, id], None);
    assert_eq!(types.join(left, right), types.union(&[left, right]));
    let [one, other] = [left, right].map(|record| {
        let layout = types.layout(record);
        types.allocate(layout, Ty::OPEN)
    });
    let joined = types.join(one, other);
    assert_eq!(types.canonical(other), joined);
    assert_eq!(types.layout(joined), types.layout(left));
    let missing_label = types.property("label", Ty::NULL, true);
    let missing_id = types.property("id", Ty::NULL, false);
    let a = types.object(&[id, missing_label], None);
    let b = types.object(&[label, missing_id], None);
    for (first, second) in [(a, b), (b, a)] {
        let [first, second] = [first, second].map(|record| {
            let layout = types.layout(record);
            types.allocate(layout, Ty::OPEN)
        });
        let joined = types.join(first, second);
        let props = types.closed_record(joined).unwrap();
        let fields = types.object_slice(props);
        for expected in [label, id] {
            let actual = fields.iter().find(|f| f.name == expected.name).unwrap();
            assert_eq!(actual.optional, expected.optional);
            let cases = types.alternatives(actual.ty);
            assert!(
                cases.contains(&expected.ty),
                "lost present field {expected:?} in {cases:?}"
            );
            assert!(cases.contains(&Ty::NULL), "lost absent field in {cases:?}");
        }
    }

    let a = types.object(&[id, label], Some(Ty::INT32));
    let b = types.object(&[extra, id], Some(Ty::DYNAMIC));
    let [one, other] = [a, b].map(|record| types.layout(record).unwrap());
    let mut pairs = ChildPairs::new(one, other).expect("two records");
    assert!(
        std::iter::from_fn(|| pairs.next_match(&types))
            .eq([(Ty::NUMBER, Ty::NUMBER), (Ty::INT32, Ty::DYNAMIC)])
    );
    let mapped = types.map_slots(one, Some(other), |_, slot, peer| peer.unwrap_or(slot));
    let wide = types.object(&[id, label], Some(Ty::DYNAMIC));
    assert_eq!(types.layout(wide), Some(mapped));
}
