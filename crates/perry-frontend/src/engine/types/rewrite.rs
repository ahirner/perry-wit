use super::{Callee, Layout, Members, ObjectProp, PropertiesId, Ty, TyKind, TypeTable};

/// Pool handles let consumers intern types between successive pairs.
pub(in crate::engine) struct ChildPairs<T = Layout> {
    left: T,
    right: T,
    next: usize,
}

#[derive(Clone, Copy)]
pub(in crate::engine) enum Slot<'a> {
    Property(usize, &'a ObjectProp),
    Item(usize),
    Terminal,
}

type Components<'a> = (&'a [Ty], &'a [ObjectProp], Option<Ty>);

impl TyKind {
    pub(super) fn components(self, types: &Members) -> Components<'_> {
        match self {
            Self::Layout(layout) => layout.components(types),
            Self::Union(id) | Self::JsonChoice(id) => (&types.lists[id], &[], None),
            Self::Caught(ty) => (&[], &[], Some(ty)),
            _ => (&[], &[], None),
        }
    }
}

impl Layout {
    fn components(self, types: &Members) -> Components<'_> {
        match self {
            Self::Array(ty) | Self::Dictionary(ty) | Self::Promise(ty, _) => (&[], &[], Some(ty)),
            Self::Record(props) => (&[], &types.properties[props], None),
            Self::Instance { fields, .. } => (&[], &types.properties[fields], None),
            Self::Function(Callee::Declared { params, result, .. }) => {
                (&[], &types.properties[params], Some(result))
            }
            Self::Function(_) => (&[], &[], None),
            Self::Tuple(id) | Self::Sequence(id, _) | Self::Collection { slots: id, .. } => {
                (&types.lists[id], &[], None)
            }
        }
    }

    fn at(self, types: &Members, slot: Slot<'_>) -> Option<Ty> {
        use Slot::*;
        let (items, props, last) = self.components(types);
        match slot {
            Property(..) if matches!(self, Self::Dictionary(_)) => last,
            Property(i, prop) if !matches!(self, Self::Function(_)) => {
                super::field(props, i, prop.name).map(|(_, field)| field.ty)
            }
            Property(i, _) => Some(props.get(i)?.ty),
            Item(_) if matches!(self, Self::Array(_)) => last,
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
            | (Record(_) | Dictionary(_), Record(_) | Dictionary(_))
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

    pub(in crate::engine) fn next_match(&mut self, types: &Members) -> Option<(Ty, Ty)> {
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
            let Some(p) = props.get(i).filter(|_| i < n) else {
                return last.zip(tail).filter(|_| i == n);
            };
            if let Some(other) = self.right.at(types, Slot::Property(i, p)) {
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
        types: &Members,
    ) -> Option<(ObjectProp, Option<ObjectProp>)> {
        let i = self.next;
        let field = *types.properties[self.left].get(i)?;
        self.next += 1;
        Some((
            field,
            super::field(&types.properties[self.right], i, field.name).map(|(_, f)| *f),
        ))
    }
}

impl AsMut<TypeTable> for TypeTable {
    fn as_mut(&mut self) -> &mut Self {
        self
    }
}

impl TypeTable {
    /// A callback may intern new members in the same table. Retain the ID across the call
    /// and allocate a replacement only after finding a changed member.
    fn rewrite_list<C: AsMut<TypeTable>, T: Copy + PartialEq, E>(
        ctx: &mut C,
        read: impl Fn(&Members) -> &[T],
        mut map: impl FnMut(&mut C, usize, T) -> Result<T, E>,
    ) -> Result<Option<Vec<T>>, E> {
        let mut changed = None;
        let mut i = 0;
        while let Some(&old) = read(&ctx.as_mut().members).get(i) {
            let next = map(ctx, i, old)?;
            if old != next || changed.is_some() {
                changed
                    .get_or_insert_with(|| {
                        let original = read(&ctx.as_mut().members);
                        let mut out = Vec::with_capacity(original.len());
                        out.extend(original.iter().take(i));
                        out
                    })
                    .push(next);
            }
            i += 1;
        }
        Ok(changed)
    }

    pub(in crate::engine) fn map_children<C: AsMut<TypeTable>>(
        ctx: &mut C,
        ty: Ty,
        mut map: impl FnMut(&mut C, Ty) -> Ty,
    ) -> Ty {
        let Ok(mapped) = Self::try_map_children(ctx, ty, |ctx, child| {
            Ok::<_, std::convert::Infallible>(map(ctx, child))
        });
        mapped
    }

    pub(in crate::engine) fn try_map_children<C: AsMut<TypeTable>, E>(
        ctx: &mut C,
        ty: Ty,
        mut map: impl FnMut(&mut C, Ty) -> Result<Ty, E>,
    ) -> Result<Ty, E> {
        Ok(match ctx.as_mut().form(ty) {
            TyKind::Union(span) => {
                match Self::rewrite_list(ctx, |m| &m.lists[span], |ctx, _, child| map(ctx, child))?
                {
                    None => ty,
                    Some(members) => ctx.as_mut().union(&members),
                }
            }
            TyKind::Layout(layout) => {
                let mapped = Self::try_map_slots(ctx, layout, |ctx, _, child| map(ctx, child))?;
                if mapped == layout {
                    ty
                } else {
                    ctx.as_mut().describe(mapped)
                }
            }
            _ => ty,
        })
    }

    pub(in crate::engine) fn map_layout<C: AsMut<TypeTable>>(
        ctx: &mut C,
        layout: Layout,
        mut map: impl FnMut(&mut C, Ty) -> Ty,
    ) -> Layout {
        Self::map_slots(ctx, layout, None, |ctx, slot, _| map(ctx, slot))
    }

    pub(in crate::engine) fn map_slots<C: AsMut<TypeTable>>(
        ctx: &mut C,
        layout: Layout,
        other: Option<Layout>,
        mut map: impl FnMut(&mut C, Ty, Option<Ty>) -> Ty,
    ) -> Layout {
        let Ok(mapped) = Self::try_map_slots(ctx, layout, |ctx, slot, child| {
            let peer = other.and_then(|other| other.at(&ctx.as_mut().members, slot));
            Ok::<_, std::convert::Infallible>(map(ctx, child, peer))
        });
        mapped
    }

    pub(in crate::engine) fn try_map_slots<C: AsMut<TypeTable>, E>(
        ctx: &mut C,
        mut layout: Layout,
        mut map: impl FnMut(&mut C, Slot<'_>, Ty) -> Result<Ty, E>,
    ) -> Result<Layout, E> {
        if let Layout::Record(props)
        | Layout::Instance { fields: props, .. }
        | Layout::Function(Callee::Declared { params: props, .. }) = &mut layout
        {
            let fields = Self::rewrite_list(
                ctx,
                |m| &m.properties[*props],
                |ctx, i, mut field| {
                    field.ty = map(ctx, Slot::Property(i, &field), field.ty)?;
                    Ok(field)
                },
            )?;
            let types = ctx.as_mut();
            // The mapping can redirect a field type without changing its handle.
            let previous = types.object_slice(*props);
            if let Some(mut fields) = fields.or_else(|| {
                previous
                    .iter()
                    .any(|f| f.optional)
                    .then(|| previous.to_vec())
            }) {
                for field in &mut fields {
                    *field = types.normalize_field(*field);
                }
                *props = types.intern_normalized(&fields);
            }
        }
        match &mut layout {
            Layout::Array(slot)
            | Layout::Promise(slot, _)
            | Layout::Function(Callee::Declared { result: slot, .. })
            | Layout::Dictionary(slot) => *slot = map(ctx, Slot::Terminal, *slot)?,
            Layout::Tuple(span)
            | Layout::Sequence(span, _)
            | Layout::Collection { slots: span, .. } => {
                if let Some(items) = Self::rewrite_list(
                    ctx,
                    |m| &m.lists[*span],
                    |ctx, i, ty| map(ctx, Slot::Item(i), ty),
                )? {
                    *span = ctx.as_mut().type_list(&items);
                }
            }
            _ => {}
        }
        Ok(layout)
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
        TypeTable::map_children(self, ty, Self::dynamic_any)
    }
}

#[test]
fn unmatched_parameters_never_consume_a_result() {
    let mut types = TypeTable::new();
    let mut signature = |params: &[Ty], result| {
        let params = params
            .iter()
            .map(|&ty| types.property("x", ty))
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
    assert_eq!(
        pairs.next_match(&types.members),
        Some((Ty::NUMBER, Ty::INT32))
    );
    assert_eq!(
        pairs.next_match(&types.members),
        Some((Ty::STRING, Ty::VOID))
    );
    assert_eq!(pairs.next_match(&types.members), None);

    let mapped = TypeTable::map_slots(&mut types, short, Some(long), |_, slot, peer| {
        peer.unwrap_or(slot)
    });
    assert!(types.children(mapped).eq([Ty::NUMBER, Ty::STRING]));
}

#[test]
fn records_join_the_fields_of_one_name() {
    let mut types = TypeTable::new();
    let id = types.property("id", Ty::NUMBER);
    let label = types.optional_property("label", Ty::STRING);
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
    let missing_label = types.optional_property("label", Ty::NULL);
    let missing_id = types.property("id", Ty::NULL);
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
}
