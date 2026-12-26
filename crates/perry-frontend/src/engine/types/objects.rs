//! Object locations. Every object has one layout, and its slots may name any object.
use super::{
    BitSet, ChildPairs, Idx, IdxVec, NameId, ObjectId, PropertiesId, Ty, TyKind, TypeContext,
    TypeTable,
};
use crate::shapes::TypeName;
use rustc_hash::FxHashMap as HashMap;
use std::cell::{Cell, RefCell};

/// Reads and changes of types that name objects, in the order in which they happened.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::engine) enum Access {
    Read(Ty),
    Changed(Ty),
}

struct Object {
    layout: TyKind,
    ty: Ty,
    /// The declared type, whose slots check a dynamic value.
    annotation: Ty,
    /// Every value of one declared record type is this object.
    shared: bool,
    /// The machine record, with the fields of every object that meets this one in a slot.
    carrier: Option<PropertiesId>,
    unions: Vec<Ty>,
}

#[derive(PartialEq, Eq, Hash)]
enum Shape {
    List,
    Tuple,
    Promise,
    Generic(TypeName),
    Record(Vec<(NameId, bool)>, bool),
    Other(TyKind),
}

#[derive(PartialEq, Eq, Hash)]
struct Signature {
    class: usize,
    shared: bool,
    annotation: Ty,
    shape: Shape,
    slots: Vec<Result<usize, Ty>>,
}

#[derive(Default)]
pub(super) struct Objects {
    rows: IdxVec<ObjectId, Object>,
    incoming: Vec<(Ty, TyKind)>,
    settling: bool,
    pub(super) outgrown: Vec<Ty>,
    /// The object that every value of a declared record type is.
    declared: IdxVec<Ty, Option<Ty>>,
    accesses: RefCell<Vec<Access>>,
    /// A write joins the types that slots hold. Its result does not depend on them.
    writing: Cell<bool>,
    epoch: Cell<u32>,
}

impl Objects {
    pub(super) fn layout(&self, object: ObjectId) -> TyKind {
        self.rows[object].layout
    }

    pub(super) fn hold(&mut self, object: ObjectId, union: Ty) {
        self.rows[object].unions.push(union);
    }

    pub(super) fn observe(&self, ty: Ty, seen: &Cell<u32>) {
        let epoch = self.epoch.get() + 1;
        if !self.writing.get() && seen.replace(epoch) != epoch {
            self.accesses.borrow_mut().push(Access::Read(ty));
        }
    }

    fn change(&self, ty: Ty) {
        self.epoch.set(self.epoch.get() + 1);
        self.accesses.borrow_mut().push(Access::Changed(ty));
    }
}

impl TypeTable {
    pub(in crate::engine) fn allocate(&mut self, layout: TyKind, annotation: Ty) -> Ty {
        let ty = self.intern_kind(TyKind::At(self.objects.rows.next_id()));
        self.objects.rows.push(Object {
            layout,
            ty,
            annotation,
            shared: false,
            carrier: None,
            unions: Vec::new(),
        });
        ty
    }

    pub(in crate::engine) fn object_count(&self) -> usize {
        self.objects.rows.len()
    }

    pub(in crate::engine) fn carry(&mut self, ty: Ty, carrier: PropertiesId) {
        if let Some(object) = self.object_of(ty) {
            self.objects.rows[object].carrier = Some(carrier);
        }
    }

    pub(crate) fn carrier(&self, ty: Ty) -> Option<PropertiesId> {
        self.objects.rows[self.object_of(ty)?].carrier
    }

    /// Whether two types can name one object.
    pub(in crate::engine) fn pairs(&self, ty: Ty, object: Ty) -> bool {
        self.describe_one_object(self.kind(ty), self.kind(object))
    }

    /// The unions that name objects.
    pub(in crate::engine) fn unions(&self) -> Vec<Ty> {
        (self.entries.iter_enumerated())
            .filter(|&(ty, info)| {
                info.names_object
                    && matches!(info.kind, TyKind::Union(_))
                    && info.current.get() == ty
            })
            .map(|(ty, _)| ty)
            .collect()
    }

    /// The type of each object that no other object replaced.
    pub(crate) fn objects(&self) -> Vec<Ty> {
        (self.objects.rows.iter().map(|row| row.ty))
            .filter(|&ty| self.canonical(ty) == ty)
            .collect()
    }

    /// The current layout of an object, as a type whose slots name objects.
    pub(in crate::engine) fn layout(&mut self, ty: Ty) -> Ty {
        let layout = self.kind(ty);
        self.intern_kind(layout)
    }

    pub(in crate::engine) fn names_object(&self, ty: Ty) -> bool {
        self.entries[self.canonical(ty)].names_object
    }

    pub(crate) fn object_of(&self, ty: Ty) -> Option<ObjectId> {
        match self.form(ty) {
            TyKind::At(object) => Some(object),
            _ => None,
        }
    }

    pub(in crate::engine) fn annotation(&self, ty: Ty) -> Ty {
        self.object_of(ty)
            .map_or(Ty::OPEN, |object| self.objects.rows[object].annotation)
    }

    pub(in crate::engine) fn annotate(&mut self, ty: Ty, annotation: Ty) {
        if let Some(object) = self.object_of(ty)
            && self.objects.rows[object].annotation == Ty::OPEN
        {
            self.objects.rows[object].annotation = annotation;
        }
    }

    pub(in crate::engine) fn declared(&self, ty: Ty) -> Option<Ty> {
        let object = self.objects.declared.get(ty).copied().flatten()?;
        Some(self.canonical(object))
    }

    pub(in crate::engine) fn declare(&mut self, ty: Ty, object: Ty) {
        *self.objects.declared.slot(ty) = Some(object);
    }

    pub(in crate::engine) fn is_shared(&self, ty: Ty) -> bool {
        self.object_of(ty)
            .is_some_and(|object| self.objects.rows[object].shared)
    }

    pub(in crate::engine) fn share(&mut self, ty: Ty) {
        if let Some(object) = self.object_of(ty) {
            self.objects.rows[object].shared = true;
        }
    }

    /// Join `layout` into the object that `ty` names.
    pub(in crate::engine) fn store(&mut self, ty: Ty, layout: TyKind) {
        debug_assert!(
            self.object_of(ty).is_some(),
            "stored a layout in {:?}",
            self.form(ty)
        );
        self.objects.incoming.push((ty, layout));
        self.settle();
    }

    pub(in crate::engine) fn write<R>(&mut self, join: impl FnOnce(&mut Self) -> R) -> R {
        let outer = self.enter_write(true);
        let result = join(self);
        self.enter_write(outer);
        result
    }

    pub(in crate::engine) fn enter_write(&self, writing: bool) -> bool {
        self.objects.writing.replace(writing)
    }

    /// The element slot of an array object.
    pub(in crate::engine) fn element_slot(&self, ty: Ty) -> Option<Ty> {
        match self.objects.layout(self.object_of(ty)?) {
            TyKind::Array(slot) => Some(self.canonical(slot)),
            _ => None,
        }
    }

    /// Make the objects one that two types name in the same place. Returns whether there were
    /// two.
    pub(in crate::engine) fn connect(&mut self, left: Ty, right: Ty) -> bool {
        self.write(|types| types.connect_slots(left, right));
        let merged = !self.objects.incoming.is_empty();
        self.settle();
        merged
    }

    /// Whether the description `ty` names an object that belongs to no declaration.
    pub(in crate::engine) fn names_new_object(&self, ty: Ty) -> bool {
        self.reaches(ty, Self::form, &mut |types, ty| {
            types.object_of(ty).is_some() && !types.is_shared(ty)
        })
    }

    fn connect_slots(&mut self, left: Ty, right: Ty) {
        let [left, right] = [left, right].map(|ty| self.alternatives(ty).to_vec());
        for &a in &left {
            for &b in &right {
                match (self.form(a), self.form(b)) {
                    (TyKind::At(_), TyKind::At(_)) => {
                        if let Some(peer) = self.peer(&[a], 1, b) {
                            self.link(peer, b);
                        }
                    }
                    (a, b) => {
                        if let Some(mut slots) = ChildPairs::new(a, b) {
                            while let Some((a, b)) = slots.next_match(self) {
                                self.connect_slots(a, b);
                            }
                        }
                    }
                }
            }
        }
    }

    /// Make objects with equal layouts one, so that equal types have one machine layout.
    pub(in crate::engine) fn link_equal(&mut self) {
        let objects = self.objects();
        let mut classes: HashMap<Ty, usize> = objects.iter().map(|&ty| (ty, 0)).collect();
        let mut count = 1;
        loop {
            let mut signatures = HashMap::default();
            let mut next = HashMap::default();
            for &ty in &objects {
                let signature = self.signature(ty, &classes);
                let fresh = signatures.len();
                next.insert(ty, *signatures.entry(signature).or_insert(fresh));
            }
            classes = next;
            if signatures.len() == count {
                break;
            }
            count = signatures.len();
        }
        let mut first = vec![None; count];
        for ty in objects {
            let peer = *first[classes[&ty]].get_or_insert(ty);
            self.link(peer, ty);
        }
        self.settle();
    }

    /// The layout of an object, with the class of each object that its slots name.
    fn signature(&self, ty: Ty, classes: &HashMap<Ty, usize>) -> Signature {
        let layout = self.kind(ty);
        let shape = match layout {
            TyKind::Array(_) => Shape::List,
            TyKind::Tuple(_) => Shape::Tuple,
            TyKind::Promise(..) => Shape::Promise,
            TyKind::Generic { base, .. } => Shape::Generic(base),
            TyKind::Object { props, index } => Shape::Record(
                (self.object_slice(props).iter())
                    .map(|field| (field.name, field.optional))
                    .collect(),
                index.is_some(),
            ),
            other => Shape::Other(other),
        };
        let mut slots = Vec::new();
        for slot in self.children(layout) {
            let mut arms: Vec<_> = (self.alternatives(slot).iter())
                .map(|&arm| classes.get(&arm).copied().ok_or(arm))
                .collect();
            arms.sort_unstable();
            arms.dedup();
            slots.push(Err(Ty::BOTTOM));
            slots.extend(arms);
        }
        Signature {
            class: classes[&ty],
            shared: self.is_shared(ty),
            annotation: self.annotation(ty),
            shape,
            slots,
        }
    }

    /// Whether two objects that meet in one slot are one object. Other objects stay choices.
    pub(super) fn describe_one_object(&self, left: TyKind, right: TyKind) -> bool {
        match (left, right) {
            (TyKind::Tuple(a), TyKind::Tuple(b)) => {
                let (a, b) = (self.ty_slice(a), self.ty_slice(b));
                a.len() == b.len() && !(a.iter().zip(b)).any(|(&a, &b)| self.excludes(a, b))
            }
            (
                TyKind::Object { props, index },
                TyKind::Object {
                    props: other,
                    index: entry,
                },
            ) => {
                let (fields, others) = (self.object_slice(props), self.object_slice(other));
                index.is_some() == entry.is_some()
                    && fields.len() == others.len()
                    && fields.iter().enumerate().all(|(i, field)| {
                        self.matching_field(other, i, field.name)
                            .is_some_and(|(_, other)| !self.excludes(field.ty, other.ty))
                    })
            }
            (
                TyKind::Generic { base, args },
                TyKind::Generic {
                    base: other,
                    args: others,
                },
            ) => base == other && self.ty_slice(args).len() == self.ty_slice(others).len(),
            (TyKind::Promise(..), TyKind::Promise(..)) => true,
            _ => left.lists() && right.lists(),
        }
    }

    /// Whether two slots hold literals that exclude each other, as the tags of two choices do.
    fn excludes(&self, left: Ty, right: Ty) -> bool {
        let [left, right] = [left, right].map(|ty| self.alternatives(ty));
        let literal = |&ty: &Ty| {
            matches!(
                self.form(ty),
                TyKind::Literal(_) | TyKind::NumberLiteral(_) | TyKind::BooleanLiteral(_)
            )
        };
        left.iter().chain(right).all(literal) && !left.iter().any(|ty| right.contains(ty))
    }

    /// The object among the first `count` members that is one object with `ty`.
    pub(super) fn peer(&self, members: &[Ty], count: usize, ty: Ty) -> Option<Ty> {
        let layout = self.objects.layout(self.object_of(ty)?);
        (members[..count].iter().copied()).find(|&member| {
            self.object_of(member)
                .is_some_and(|peer| self.describe_one_object(self.objects.layout(peer), layout))
        })
    }

    /// Make two objects one, with the slots of both.
    pub(super) fn link(&mut self, left: Ty, right: Ty) {
        let (Some(left), Some(right)) = (self.object_of(left), self.object_of(right)) else {
            return;
        };
        if left == right {
            return;
        }
        let (root, alias) = if left.index() < right.index() {
            (left, right)
        } else {
            (right, left)
        };
        let kept = self.objects.rows[root].ty;
        let retired = &mut self.objects.rows[alias];
        let (layout, ty) = (retired.layout, retired.ty);
        let (annotation, shared) = (retired.annotation, retired.shared);
        let unions = std::mem::take(&mut retired.unions);
        let row = &mut self.objects.rows[root];
        row.shared |= shared;
        if row.annotation == Ty::OPEN {
            row.annotation = annotation;
        }
        self.entries[ty].current.set(kept);
        self.objects.incoming.push((kept, layout));
        self.objects.change(ty);
        self.regroup(unions);
    }

    pub(super) fn settle(&mut self) {
        if std::mem::replace(&mut self.objects.settling, true) {
            return;
        }
        while let Some((ty, layout)) = self.objects.incoming.pop() {
            let TyKind::At(object) = self.form(ty) else {
                continue;
            };
            let current = self.current_layout(object);
            let next = self.write(|types| types.join_layouts(current, layout));
            if self.form(ty) != TyKind::At(object) || self.objects.rows[object].layout != current {
                self.objects.incoming.push((ty, next));
            } else if next != current {
                self.objects.rows[object].layout = next;
                self.objects.change(self.objects.rows[object].ty);
                let unions = self.objects.rows[object].unions.clone();
                self.regroup(unions);
            }
        }
        self.objects.settling = false;
    }

    /// The layout of an object, whose slots name merged objects by their one type.
    fn current_layout(&mut self, object: ObjectId) -> TyKind {
        let layout = self.objects.rows[object].layout;
        if self
            .children(layout)
            .all(|slot| self.canonical(slot) == slot)
        {
            return layout;
        }
        let described = self.intern_kind(layout);
        let described = self.map_children(described, |types, slot| types.canonical(slot));
        let layout = self.entries[described].kind;
        self.objects.rows[object].layout = layout;
        layout
    }

    /// Unions that name an object follow each change of its layout.
    fn regroup(&mut self, unions: Vec<Ty>) {
        for union in unions {
            let TyKind::Union(members) = self.entries[union].kind else {
                continue;
            };
            if self.canonical(union) != union {
                continue;
            }
            let members = self.members[members].to_vec();
            let current = self.union(&members);
            if current != union && self.canonical(union) == union {
                self.entries[union].current.set(current);
                self.objects.change(union);
            }
        }
    }

    pub(in crate::engine) fn take_outgrown(&mut self) -> Option<Ty> {
        self.objects.outgrown.pop()
    }

    pub(in crate::engine) fn take_accesses(&mut self) -> Vec<Access> {
        let accesses = self.objects.accesses.get_mut();
        if accesses.is_empty() {
            return Vec::new();
        }
        self.objects.epoch.set(self.objects.epoch.get() + 1);
        std::mem::take(accesses)
    }

    /// Whether `ty` or anything that its objects hold satisfies `test`.
    pub(crate) fn holds(&self, ty: Ty, test: &mut impl FnMut(&Self, Ty) -> bool) -> bool {
        self.reaches(ty, Self::kind, test)
    }

    pub(super) fn reaches(
        &self,
        ty: Ty,
        layout: fn(&Self, Ty) -> TyKind,
        test: &mut impl FnMut(&Self, Ty) -> bool,
    ) -> bool {
        let mut seen = BitSet::default();
        let mut pending = vec![ty];
        while let Some(ty) = pending.pop() {
            let ty = self.canonical(ty);
            if !seen.insert(ty.index()) {
                continue;
            }
            if test(self, ty) {
                return true;
            }
            let kind = layout(self, ty);
            if Self::stores_children(kind) {
                pending.extend(self.children(kind));
            }
        }
        false
    }
}
