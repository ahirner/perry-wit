//! Object locations. Every object has one layout, and its slots may name any object.
use super::{
    BitSet, Callee, ChildPairs, ClassInstId, Collection, Idx, IdxVec, Layout, NameId, ObjectId,
    ObjectProp, PropertiesId, Ty, TyKind, TypeContext, TypeTable,
};
use rustc_hash::FxHashMap as HashMap;
use std::cell::{Cell, RefCell};

/// Reads and changes of types that name objects, in the order in which they happened.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::engine) enum Access {
    Read(Ty),
    Changed(Ty),
}

struct Object {
    /// `None` until the object receives a value.
    layout: Option<Layout>,
    ty: Ty,
    /// The declared type, whose slots check a dynamic value.
    annotation: Ty,
    /// Every value of one declared record type is this object.
    shared: bool,
    /// Origins list every value that is this object, unknown code holds none of them, and the
    /// layout of a record shows every property.
    listed: bool,
    /// Code changes the record in place or takes it out of a box. A variant can do neither.
    keeps_record: bool,
    /// The machine record, with the fields of every object that meets this one in a slot.
    carrier: Option<PropertiesId>,
}

#[derive(PartialEq, Eq, Hash)]
enum Shape {
    List,
    Tuple,
    Promise,
    Collection(Collection),
    Record(Vec<(NameId, bool)>),
    Dictionary,
    Instance(ClassInstId),
    Unknown,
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
    incoming: Vec<(Ty, Layout)>,
    /// Unions whose members became one with others before they were interned.
    pub(super) stale: Vec<Ty>,
    settling: bool,
    pub(super) outgrown: Vec<Ty>,
    /// The layout of these objects never changes.
    functions: HashMap<Callee, Ty>,
    /// The object that every value of a declared record type is.
    declared: IdxVec<Ty, Option<Ty>>,
    accesses: RefCell<Vec<Access>>,
    /// A write joins the types that slots hold. Its result does not depend on them.
    writing: Cell<bool>,
    epoch: Cell<u32>,
}

impl Objects {
    pub(super) fn layout(&self, object: ObjectId) -> Option<Layout> {
        self.rows[object].layout
    }

    pub(super) fn is_function(&self, object: ObjectId) -> bool {
        matches!(self.layout(object), Some(Layout::Function(_)))
    }

    pub(super) fn observe(&self, ty: Ty, seen: &Cell<u32>) {
        let epoch = self.epoch.get() + 1;
        if !self.writing.get() && seen.replace(epoch) != epoch {
            self.accesses.borrow_mut().push(Access::Read(ty));
        }
    }

    pub(super) fn change(&self, ty: Ty) {
        self.epoch.set(self.epoch.get() + 1);
        self.accesses.borrow_mut().push(Access::Changed(ty));
    }
}

impl TypeTable {
    pub(in crate::engine) fn allocate(
        &mut self,
        layout: impl Into<Option<Layout>>,
        annotation: Ty,
    ) -> Ty {
        let object = self.objects.rows.push(Object {
            layout: layout.into(),
            ty: Ty::BOTTOM,
            annotation,
            shared: false,
            listed: false,
            keeps_record: false,
            carrier: None,
        });
        let ty = self.intern_kind(TyKind::At(object));
        self.objects.rows[object].ty = ty;
        ty
    }

    pub(in crate::engine) fn function(&mut self, callee: Callee) -> Ty {
        if let Some(&function) = self.objects.functions.get(&callee) {
            return function;
        }
        let function = self.allocate(Layout::Function(callee), Ty::OPEN);
        self.objects.functions.insert(callee, function);
        function
    }

    /// No write changes the function of an object, so this logs no read.
    pub(crate) fn callee(&self, ty: Ty) -> Option<Callee> {
        match self.objects.layout(self.object_of(ty)?) {
            Some(Layout::Function(callee)) => Some(callee),
            _ => None,
        }
    }

    pub(in crate::engine) fn instance(&mut self, class: ClassInstId, names: &[&str]) -> Ty {
        let fields: Vec<_> = (names.iter())
            .map(|name| self.property(name, Ty::BOTTOM, false))
            .collect();
        let layout = self.instance_fields(class, &fields);
        let instance = self.allocate(layout, Ty::OPEN);
        self.share(instance);
        instance
    }

    pub(in crate::engine) fn instance_fields(
        &mut self,
        class: ClassInstId,
        fields: &[ObjectProp],
    ) -> Layout {
        let fields = self.intern_properties(fields);
        Layout::Instance { class, fields }
    }

    pub(crate) fn instance_field(&self, ty: Ty, name: &str) -> Option<Ty> {
        let Some(Layout::Instance { fields, .. }) = self.layout(ty) else {
            return None;
        };
        let (_, field) = self.named_field(fields, 0, name)?;
        Some(self.canonical(field.ty))
    }

    /// No write changes the class of an object, so this logs no read.
    pub(crate) fn class_of(&self, ty: Ty) -> Option<ClassInstId> {
        match self.objects.layout(self.object_of(ty)?) {
            Some(Layout::Instance { class, .. }) => Some(class),
            _ => None,
        }
    }

    /// Whether the machine layout of `ty` is a record, which alone can hold itself.
    pub(crate) fn has_record(&self, ty: Ty) -> bool {
        self.closed_record(ty).is_some() || self.class_of(ty).is_some()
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
        (self.layout(ty).zip(self.layout(object)))
            .is_some_and(|(left, right)| self.describe_one_object(left, right))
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

    pub(crate) fn objects(&self) -> Vec<Ty> {
        (self.objects.rows.iter())
            .filter(|row| !matches!(row.layout, Some(Layout::Function(_))))
            .map(|row| row.ty)
            .filter(|&ty| self.canonical(ty) == ty)
            .collect()
    }

    pub(in crate::engine) fn describe(&mut self, layout: Layout) -> Ty {
        self.intern_kind(TyKind::Layout(layout))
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
        let Some(object) = self.object_of(ty) else {
            return Ty::OPEN;
        };
        let row = &self.objects.rows[object];
        self.objects.observe(row.ty, &self.entries[row.ty].seen);
        self.canonical(row.annotation)
    }

    pub(in crate::engine) fn annotate(&mut self, ty: Ty, annotation: Ty) {
        let Some(object) = self.object_of(ty) else {
            return;
        };
        let row = &mut self.objects.rows[object];
        if row.annotation == Ty::OPEN && annotation != Ty::OPEN {
            row.annotation = annotation;
            let ty = row.ty;
            self.objects.change(ty);
        }
    }

    /// Values of either declared type can be the object, so each of its slots has both types.
    fn join_annotations(&mut self, object: Ty, other: Ty) {
        let held = self.annotation(object);
        if held == other || other == Ty::OPEN {
            return;
        }
        if held == Ty::OPEN {
            return self.annotate(object, other);
        }
        let one_layout = match (self.form(held), self.form(other)) {
            (TyKind::Layout(left), TyKind::Layout(right))
                if left.lists() && right.lists()
                    || !matches!(left, Layout::Function(_))
                        && ChildPairs::new(left, right).is_some() =>
            {
                Some((left, right))
            }
            _ => None,
        };
        let joined = match one_layout {
            Some((left, right)) => {
                let joined = self.join_layouts(left, right);
                self.describe(joined)
            }
            None => self.union(&[held, other]),
        };
        if let Some(object) = self.object_of(object)
            && self.canonical(held) != joined
        {
            let row = &mut self.objects.rows[object];
            row.annotation = joined;
            let ty = row.ty;
            self.objects.change(ty);
        }
    }

    pub(in crate::engine) fn declared(&self, ty: Ty) -> Option<Ty> {
        let object = self.objects.declared.get(ty).copied().flatten()?;
        Some(self.canonical(object))
    }

    pub(in crate::engine) fn declare(&mut self, ty: Ty, object: Ty) {
        *self.objects.declared.slot(ty) = Some(object);
    }

    pub(super) fn inherit_declared(&mut self, ty: Ty, current: Ty) {
        if let Some(object) = self.declared(ty) {
            match self.declared(current) {
                Some(other) => {
                    self.link(object, other);
                }
                None => self.declare(current, object),
            }
        }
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

    pub(in crate::engine) fn is_listed(&self, ty: Ty) -> bool {
        (self.object_of(ty)).is_some_and(|object| self.objects.rows[object].listed)
    }

    pub(in crate::engine) fn list(&mut self, ty: Ty) {
        if let Some(object) = self.object_of(ty) {
            self.objects.rows[object].listed = true;
        }
    }

    pub(in crate::engine) fn unlist(&mut self, ty: Ty) {
        if let Some(object) = self.object_of(ty)
            && std::mem::take(&mut self.objects.rows[object].listed)
        {
            self.objects.change(self.objects.rows[object].ty);
        }
    }

    pub(in crate::engine) fn keep_records(&mut self, ty: Ty) {
        for arm in self.alternatives(ty).to_vec() {
            if let Some(object) = self.object_of(arm) {
                self.objects.rows[object].keeps_record = true;
            }
        }
    }

    pub(in crate::engine) fn keeps_record(&self, ty: Ty) -> bool {
        (self.object_of(ty)).is_some_and(|object| self.objects.rows[object].keeps_record)
    }

    /// Join `layout` into the object that `ty` names.
    pub(in crate::engine) fn store(&mut self, ty: Ty, layout: Layout) {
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
            Some(Layout::Array(slot)) => Some(self.canonical(slot)),
            _ => None,
        }
    }

    /// Make the objects one that two types name in the same place. Returns whether there were
    /// two.
    pub(in crate::engine) fn connect(&mut self, left: Ty, right: Ty) -> bool {
        let merged = self.write(|types| types.connect_slots(left, right));
        self.settle();
        merged
    }

    /// Whether the description `ty` names an object that belongs to no declaration.
    pub(in crate::engine) fn names_new_object(&self, ty: Ty) -> bool {
        self.reaches(ty, Self::form, &mut |types, ty| {
            types.names_object(ty) && types.object_of(ty).is_some() && !types.is_shared(ty)
        })
    }

    /// Make two objects one, whatever their layouts are so far.
    pub(in crate::engine) fn unite(&mut self, left: Ty, right: Ty) {
        self.link(left, right);
        self.settle();
    }

    fn connect_slots(&mut self, left: Ty, right: Ty) -> bool {
        if self.canonical(left) == self.canonical(right) {
            return false;
        }
        let mut merged = false;
        let [left, right] = [left, right].map(|ty| self.alternatives(ty).to_vec());
        for &a in &left {
            for &b in &right {
                match (self.form(a), self.form(b)) {
                    (TyKind::At(_), TyKind::At(_)) => {
                        if let Some(peer) = self.peer(&[a], 1, b) {
                            merged |= self.link(peer, b);
                        }
                    }
                    (TyKind::Layout(a), TyKind::Layout(b)) => {
                        if let Some(mut slots) = ChildPairs::new(a, b) {
                            while let Some((a, b)) = slots.next_match(self) {
                                merged |= self.connect_slots(a, b);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        merged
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
        let layout = self.layout(ty);
        let shape = match layout {
            Some(Layout::Array(_)) => Shape::List,
            Some(Layout::Tuple(_)) => Shape::Tuple,
            Some(Layout::Promise(..)) => Shape::Promise,
            Some(Layout::Collection { class, .. }) => Shape::Collection(class),
            Some(Layout::Record(props)) => Shape::Record(
                (self.object_slice(props).iter())
                    .map(|field| (field.name, field.optional))
                    .collect(),
            ),
            Some(Layout::Dictionary(_)) => Shape::Dictionary,
            Some(Layout::Instance { class, .. }) => Shape::Instance(class),
            Some(Layout::Function(_)) | None => Shape::Unknown,
        };
        let mut slots = Vec::new();
        for slot in layout.into_iter().flat_map(|layout| self.children(layout)) {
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
    pub(super) fn describe_one_object(&self, left: Layout, right: Layout) -> bool {
        match (left, right) {
            (Layout::Tuple(a), Layout::Tuple(b)) => {
                let (a, b) = (self.ty_slice(a), self.ty_slice(b));
                a.len() == b.len() && !(a.iter().zip(b)).any(|(&a, &b)| self.excludes(a, b))
            }
            (Layout::Record(props), Layout::Record(other)) => {
                let (fields, others) = (self.object_slice(props), self.object_slice(other));
                fields.len() == others.len()
                    && fields.iter().enumerate().all(|(i, field)| {
                        self.matching_field(other, i, field.name)
                            .is_some_and(|(_, other)| !self.excludes(field.ty, other.ty))
                    })
            }
            (Layout::Dictionary(_), Layout::Dictionary(_)) => true,
            (
                Layout::Collection { class, slots },
                Layout::Collection {
                    class: other,
                    slots: others,
                },
            ) => class == other && self.ty_slice(slots).len() == self.ty_slice(others).len(),
            (Layout::Promise(..), Layout::Promise(..)) => true,
            (Layout::Instance { class: a, .. }, Layout::Instance { class: b, .. }) => a == b,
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
        let layout = self.objects.layout(self.object_of(ty)?)?;
        (members[..count].iter().copied()).find(|&member| {
            (self.object_of(member))
                .and_then(|peer| self.objects.layout(peer))
                .is_some_and(|peer| self.describe_one_object(peer, layout))
        })
    }

    /// Returns whether there were two objects.
    pub(super) fn link(&mut self, left: Ty, right: Ty) -> bool {
        let (Some(left), Some(right)) = (self.object_of(left), self.object_of(right)) else {
            return false;
        };
        if left == right {
            return false;
        }
        let (root, alias) = if left.index() < right.index() {
            (left, right)
        } else {
            (right, left)
        };
        let kept = self.objects.rows[root].ty;
        let retired = &mut self.objects.rows[alias];
        let (layout, ty) = (retired.layout, retired.ty);
        let (annotation, shared, listed) = (retired.annotation, retired.shared, retired.listed);
        let keeps_record = retired.keeps_record;
        self.objects.rows[root].shared |= shared;
        self.objects.rows[root].keeps_record |= keeps_record;
        if !listed {
            self.unlist(kept);
        }
        self.objects
            .incoming
            .extend(layout.map(|layout| (kept, layout)));
        self.replace(ty, kept);
        self.write(|types| types.join_annotations(kept, annotation));
        true
    }

    pub(super) fn settle(&mut self) {
        if std::mem::replace(&mut self.objects.settling, true) {
            return;
        }
        loop {
            if let Some(union) = self.objects.stale.pop() {
                self.refresh(union);
                continue;
            }
            let Some((ty, layout)) = self.objects.incoming.pop() else {
                break;
            };
            let TyKind::At(object) = self.form(ty) else {
                continue;
            };
            let current = self.current_layout(object);
            let next = match current {
                Some(current) => self.write(|types| types.join_layouts(current, layout)),
                None => layout,
            };
            if self.form(ty) != TyKind::At(object) || self.objects.rows[object].layout != current {
                self.objects.incoming.push((ty, next));
            } else if current != Some(next) {
                let row = &mut self.objects.rows[object];
                row.layout = Some(next);
                let ty = row.ty;
                self.objects.change(ty);
                for holder in self.entries[ty].holders.clone() {
                    if matches!(self.entries[holder].kind, TyKind::Union(_)) {
                        self.refresh(holder);
                    }
                }
            }
        }
        self.objects.settling = false;
    }

    /// The layout of an object, whose slots name merged objects by their one type.
    fn current_layout(&mut self, object: ObjectId) -> Option<Layout> {
        let layout = self.objects.rows[object].layout?;
        let current = self.map_layout(layout, |types, slot| types.canonical(slot));
        self.objects.rows[object].layout = Some(current);
        Some(current)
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

#[test]
fn descriptions_of_one_object_stay_one_type() {
    let mut types = TypeTable::new();
    let [left, right] =
        [Ty::NUMBER, Ty::STRING].map(|slot| types.allocate(Layout::Array(slot), Ty::OPEN));
    let describe = |types: &mut TypeTable, list| {
        let rows = types.array(list);
        let choice = types.union(&[list, Ty::NULL]);
        let field = types.property("choice", choice, false);
        (rows, types.object(&[field], None))
    };
    let (rows, record) = describe(&mut types, left);
    let (others, other) = describe(&mut types, right);
    let [first, second] = [Ty::BOOLEAN, Ty::NUMBER].map(|slot| {
        let field = types.property("only", slot, false);
        let layout = types.object(&[field], None);
        types.allocate(types.layout(layout), layout)
    });
    types.declare(record, first);
    types.declare(other, second);

    assert!(types.connect(left, right));
    assert_eq!(types.canonical(rows), types.canonical(others));
    assert_eq!(types.canonical(record), types.canonical(other));
    assert_eq!(
        types.canonical(first),
        types.canonical(second),
        "two objects of one declared type"
    );
    let (later, described) = describe(&mut types, right);
    assert_eq!(types.canonical(rows), later);
    assert_eq!(types.canonical(record), described);

    let declared = types.annotation(first);
    let slots: Vec<_> = types.children(types.kind(declared)).collect();
    let both = types.union(&[Ty::BOOLEAN, Ty::NUMBER]);
    assert_eq!(slots, [both], "lost a declared type");
}
