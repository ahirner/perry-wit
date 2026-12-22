//! Allocation identities and stable slot facts, independent of physical storage.
//! Writes join into slots, and readers subscribe to slots and possible object identities.
use super::*;
use crate::join::Monotone;
use crate::{
    heap::FieldGetOp,
    intrinsics::Combinator,
    optional::present_type,
    types::{ArrayType, RecordType, ValueUnionType, VariantType},
};

mod operations;
mod queries;
mod specialize;
pub(super) use specialize::LayoutCache;

use crate::semantics::OperationKind;

macro_rules! heap_index {
    ($id:ident, $ty:ty, $table:ident) => {
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
        pub(super) struct $id(usize);
        impl std::ops::Index<$id> for HeapFacts {
            type Output = $ty;
            fn index(&self, id: $id) -> &$ty {
                &self.$table[id.0]
            }
        }
        impl std::ops::IndexMut<$id> for HeapFacts {
            fn index_mut(&mut self, id: $id) -> &mut $ty {
                &mut self.$table[id.0]
            }
        }
    };
}

heap_index!(CellId, Cell, cells);
heap_index!(ObjectId, Object, objects);

#[derive(Clone, Copy, PartialEq, Eq)]
struct Slots {
    start: CellId,
    end: usize,
}

impl Slots {
    fn at(self, slot: crate::semantics::Slot) -> CellId {
        let field = self.start.0 + slot.index();
        debug_assert!(field < self.end);
        CellId(field)
    }
    fn iter(self) -> impl ExactSizeIterator<Item = CellId> {
        (self.start.0..self.end).map(CellId)
    }
}

#[derive(PartialEq, Eq)]
enum Layout {
    Unknown,
    Numeric,
    Slots(Slots),
    #[expect(
        clippy::box_collection,
        reason = "An inline case table enlarges every heap cell"
    )]
    Cases(Box<std::collections::HashMap<String, CellId>>),
    Link(CellId),
}

/// Sorted, deduplicated allocation identities for a heap cell.
/// Inline up to one identity; capped at `FactLimits::max_origins`.
#[derive(Default)]
enum Objects {
    #[default]
    Empty,
    One(ObjectId),
    Many(Vec<ObjectId>),
}

impl Objects {
    fn as_slice(&self) -> &[ObjectId] {
        match self {
            Self::Empty => &[],
            Self::One(only) => std::slice::from_ref(only),
            Self::Many(list) => list,
        }
    }

    fn iter(&self) -> std::slice::Iter<'_, ObjectId> {
        self.as_slice().iter()
    }

    fn len(&self) -> usize {
        self.as_slice().len()
    }

    fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    fn first(&self) -> Option<&ObjectId> {
        self.as_slice().first()
    }

    fn contains(&self, object: ObjectId) -> bool {
        match self {
            Self::Empty => false,
            Self::One(only) => *only == object,
            Self::Many(list) => list.binary_search(&object).is_ok(),
        }
    }

    fn insert(&mut self, object: ObjectId) -> bool {
        match self {
            Self::Empty => {
                *self = Self::One(object);
                true
            }
            Self::One(only) => {
                if *only == object {
                    return false;
                }
                let list = if *only < object {
                    vec![*only, object]
                } else {
                    vec![object, *only]
                };
                *self = Self::Many(list);
                true
            }
            Self::Many(list) => match list.binary_search(&object) {
                Ok(_) => false,
                Err(index) => {
                    list.insert(index, object);
                    true
                }
            },
        }
    }

    fn replace_with_single(&mut self, object: ObjectId) {
        *self = Self::One(object);
    }
}

type Readers = SmallSet<Work, 2>;

pub(super) struct Cell {
    layout: Layout,
    ty: TypeHandle,
    objects: Objects,
    summarized: bool,
    facts: ValueFacts,
    readers: Readers,
}

pub(super) struct Object {
    contents: Contents,
    open: bool,
}

enum Contents {
    Record(Slots),
    Cases(TypeHandle, Slots),
    Promise(CellId),
    Array {
        element: CellId,
        length: Range,
        holes: bool,
        readers: Readers,
    },
}

impl Contents {
    fn slots(&self) -> Slots {
        match self {
            Self::Record(slots) | Self::Cases(_, slots) => *slots,
            Self::Array { element, .. } | Self::Promise(element) => Slots {
                start: *element,
                end: element.0 + 1,
            },
        }
    }
}

#[derive(PartialEq, Eq, Hash)]
enum Shared {
    Global(Identifier),
    Exception(u32, TypeHandle),
    Resource(u32),
}

#[derive(Default)]
pub(super) struct HeapFacts {
    cells: Vec<Cell>,
    affected: std::cell::OnceCell<ISet<usize>>,
    objects: Vec<Object>,
    summaries: HMap<TypeHandle, ObjectId>,
    recursive_layouts: HMap<TypeHandle, Option<Slots>>,
    shared: HMap<Shared, CellId>,
}

/// Completed acyclic layouts go straight into the cache. An uncached revisit
/// must therefore be on the active path.
fn reaches_recursive_layout(
    ctx: &Context,
    ty: TypeHandle,
    known: &mut HMap<TypeHandle, Option<Slots>>,
    visited: &mut HSet<TypeHandle>,
) -> bool {
    let ty = present_type(ctx, ty);
    if let Some(fields) = known.get(&ty) {
        return fields.is_some();
    }
    if !aggregate(ctx, ty) {
        return false;
    }
    if !visited.insert(ty)
        || crate::types::type_children(&*ty.deref(ctx)).is_none_or(|mut children| {
            children.any(|c| reaches_recursive_layout(ctx, c, known, visited))
        })
    {
        return true;
    }
    known.insert(ty, None);
    false
}

impl HeapFacts {
    fn length(&self, base: CellId) -> Range {
        self[base]
            .objects
            .iter()
            .fold(Range::Bottom, |range, &object| {
                let Contents::Array { length, .. } = &self[object].contents else {
                    return range;
                };
                range.join(*length)
            })
    }
}

impl ProgramFacts {
    /// Whether the program may create array holes at all.
    pub fn has_array_holes(&self) -> bool {
        self.has_array_holes
    }

    /// Whether every possible allocation stays dense, including mutations through aliases.
    pub fn array_is_dense(&self, ctx: &Context, array: Value) -> bool {
        if !self.has_array_holes {
            return true;
        }
        let Some(parent) = array
            .get_parent_block(ctx)
            .and_then(|block| block.deref(ctx).get_parent_op(ctx))
        else {
            return false;
        };
        let Some(&id) = self.generic.get(&parent) else {
            return false;
        };
        let Some(&base) = self.states[id].heap_values.get(&array) else {
            return false;
        };
        let cell = &self.heap[base];
        !cell.objects.is_empty()
            && !cell.summarized
            && cell.objects.iter().all(|&object| {
                matches!(
                    self.heap[object].contents,
                    Contents::Array { holes: false, .. }
                )
            })
    }

    pub(crate) fn array_length(&self, function: &FuncOp, array: Value) -> Option<(u32, u32)> {
        let state = &self.states[self.generic[&function.get_operation()]];
        let base = *state.heap_values.get(&array)?;
        let Range::Bounds(length) = self.heap.length(base) else {
            return None;
        };
        Some((length.lower.try_into().ok()?, length.upper.try_into().ok()?))
    }
}

/// A transfer can add aliases while traversing the original cell.
struct Aliases {
    cell: CellId,
    index: usize,
    next_id: usize,
}

impl Aliases {
    fn next(&mut self, heap: &HeapFacts) -> Option<ObjectId> {
        let objects = heap[self.cell].objects.as_slice();
        if self.index == objects.len() && objects.last().is_none_or(|&last| last.0 < self.next_id) {
            return None;
        }
        let idx = if objects
            .get(self.index)
            .is_some_and(|&o| o.0 >= self.next_id)
            && (self.index == 0 || objects[self.index - 1].0 < self.next_id)
        {
            self.index
        } else {
            objects.partition_point(|&o| o.0 < self.next_id)
        };
        let &object = objects.get(idx)?;
        self.index = idx + 1;
        self.next_id = object.0 + 1;
        Some(object)
    }
}

pub(super) fn aggregate(ctx: &Context, ty: TypeHandle) -> bool {
    crate::types::references(ctx, ty).tracked
}

fn global(ctx: &Context, slot: Value) -> Option<Identifier> {
    Some(crate::GlobalOp::of(ctx, slot)?.name(ctx))
}

impl HeapFacts {
    fn layout_root(&self, mut cell: CellId) -> CellId {
        while let Layout::Link(next) = self[cell].layout {
            cell = next;
        }
        cell
    }

    fn layout_root_mut(&mut self, cell: CellId) -> CellId {
        let root = self.layout_root(cell);
        let mut current = cell;
        while let Layout::Link(next) = self[current].layout {
            if next == root {
                break;
            }
            self[current].layout = Layout::Link(root);
            current = next;
        }
        root
    }
}

impl Solver {
    fn heap_cell(&mut self, ty: TypeHandle) -> CellId {
        let id = CellId(self.analysis.heap.cells.len());
        self.analysis.heap.cells.push(Cell {
            layout: Layout::Unknown,
            ty,
            objects: Objects::Empty,
            summarized: false,
            facts: ValueFacts::default(),
            readers: Readers::new(),
        });
        id
    }

    fn heap_value(&mut self, ctx: &Context, id: usize, value: Value) -> Option<CellId> {
        let ty = value.get_type(ctx);
        if !aggregate(ctx, ty) {
            return None;
        }
        if let Some(&cell) = self.analysis.states[id].heap_values.get(&value) {
            return Some(cell);
        }
        let cell = if let Some(op) = value.defining_op()
            && let Some(key) = Shared::read(ctx, op)
        {
            self.shared_cell(key, ty)
        } else {
            self.heap_cell(ty)
        };
        self.analysis.states[id].heap_values.insert(value, cell);
        Some(cell)
    }

    fn shared_cell(&mut self, key: Shared, ty: TypeHandle) -> CellId {
        if let Some(&cell) = self.analysis.heap.shared.get(&key) {
            return cell;
        }
        let cell = self.heap_cell(ty);
        self.analysis.heap.shared.insert(key, cell);
        cell
    }

    fn contents(&mut self, ctx: &Context, ty: TypeHandle, open: bool) -> Result<Contents> {
        let view = ty.deref(ctx);
        if view.is::<RecordType>() || view.is::<VariantType>() || view.is::<ValueUnionType>() {
            let start = CellId(self.analysis.heap.cells.len());
            if let Some(record) = view.downcast_ref::<RecordType>() {
                for &(_, field) in record.fields()? {
                    self.heap_cell(field);
                }
            } else {
                let variant = VariantType::of(ctx, ty)?;
                for (_, field) in variant.payloads() {
                    self.heap_cell(field);
                }
            }
            let fields = Slots {
                start,
                end: self.analysis.heap.cells.len(),
            };
            Ok(if view.is::<RecordType>() {
                Contents::Record(fields)
            } else {
                Contents::Cases(ty, fields)
            })
        } else if let Some(promise) = view.downcast_ref::<PromiseType>() {
            Ok(Contents::Promise(self.heap_cell(promise.value())))
        } else {
            let array = TypedHandle::<ArrayType>::from_handle(ty, ctx)?;
            Ok(Contents::Array {
                element: self.heap_cell(array.deref(ctx).element()),
                length: Range::Bottom,
                holes: open,
                readers: Readers::new(),
            })
        }
    }

    /// Recursive references have one finite set of positions. Allocations keep their own facts.
    fn recursive_layout(&mut self, ctx: &Context, ty: TypeHandle) -> Result<Option<Slots>> {
        let ty = present_type(ctx, ty);
        if !aggregate(ctx, ty) {
            return Ok(None);
        }
        if let Some(&fields) = self.analysis.heap.recursive_layouts.get(&ty) {
            return Ok(fields);
        }
        if !reaches_recursive_layout(
            ctx,
            ty,
            &mut self.analysis.heap.recursive_layouts,
            &mut HSet::new(),
        ) {
            return Ok(None);
        }
        let fields = self.contents(ctx, ty, false)?.slots();
        self.analysis
            .heap
            .recursive_layouts
            .insert(ty, Some(fields));
        for slot in fields.iter() {
            if let Some(child) = self.recursive_layout(ctx, self.analysis.heap[slot].ty)? {
                let ty = present_type(ctx, self.analysis.heap[slot].ty);
                if ty.deref(ctx).is::<VariantType>() || ty.deref(ctx).is::<ValueUnionType>() {
                    self.bind_cases(ctx, slot, ty, child)?;
                } else {
                    self.constrain_layout(slot, Layout::Slots(child))?;
                }
            }
        }
        Ok(Some(fields))
    }

    fn heap_object(&mut self, ctx: &Context, ty: TypeHandle, open: bool) -> Result<ObjectId> {
        let ty = present_type(ctx, ty);
        let contents = self.contents(ctx, ty, open)?;
        if let Some(layout) = self.recursive_layout(ctx, ty)? {
            self.share_fields(contents.slots(), layout)?;
        }
        let id = ObjectId(self.analysis.heap.objects.len());
        self.analysis.heap.objects.push(Object { contents, open });
        if open {
            self.analysis.heap.summaries.insert(ty, id);
            self.work.insert(Work::OpenObject(id));
        }
        Ok(id)
    }

    fn heap_summary(&mut self, ctx: &Context, ty: TypeHandle) -> Result<ObjectId> {
        let ty = present_type(ctx, ty);
        match self.analysis.heap.summaries.get(&ty) {
            Some(&id) => Ok(id),
            None => self.heap_object(ctx, ty, true),
        }
    }

    fn heap_allocation(
        &mut self,
        ctx: &Context,
        id: usize,
        value: Value,
    ) -> Result<Option<ObjectId>> {
        let Some(cell) = self.heap_value(ctx, id, value) else {
            return Ok(None);
        };
        self.allocated_object(ctx, cell).map(Some)
    }

    fn allocated_object(&mut self, ctx: &Context, cell: CellId) -> Result<ObjectId> {
        if let Some(&object) = self.analysis.heap[cell].objects.first() {
            return Ok(object);
        }
        let object = self.heap_object(ctx, self.analysis.heap[cell].ty, false)?;
        self.add_object(ctx, cell, object)?;
        Ok(object)
    }

    fn heap_changed(&mut self, cell: CellId) {
        for &reader in &self.analysis.heap[cell].readers {
            self.work.insert(reader);
        }
    }

    fn aliases(&mut self, cell: CellId, reader: Work) -> Aliases {
        self.analysis.heap[cell].readers.insert(reader);
        Aliases {
            cell,
            index: 0,
            next_id: 0,
        }
    }

    fn mark_open(&mut self, object: ObjectId) {
        if !self.analysis.heap[object].open {
            self.analysis.heap[object].open = true;
            self.work.insert(Work::OpenObject(object));
        }
    }

    fn open_aliases(&mut self, cell: CellId, reader: Work) {
        let mut aliases = self.aliases(cell, reader);
        while let Some(object) = aliases.next(&self.analysis.heap) {
            self.mark_open(object);
        }
    }

    /// Join physical positions before descending so recursive fields close on the same pair.
    fn share_layout(&mut self, a: CellId, b: CellId) -> Result<()> {
        let heap = &mut self.analysis.heap;
        let a = heap.layout_root_mut(a);
        let b = heap.layout_root_mut(b);
        if a == b {
            return Ok(());
        }
        let (root, alias) = if a < b { (a, b) } else { (b, a) };
        let other = std::mem::replace(&mut heap[alias].layout, Layout::Link(root));
        self.heap_changed(alias);
        self.constrain_layout(root, other)
    }

    fn share_fields(&mut self, a: Slots, b: Slots) -> Result<()> {
        if a != b {
            if a.iter().len() != b.iter().len() {
                return pliron::verify_err_noloc!(
                    crate::facts::rewrite::LosslessRepresentationErr(
                        "different numbers of fields share a layout".into()
                    )
                );
            }
            let groups = &mut self.layouts;
            if a.iter().len() > 1 {
                if groups.in_same_set(a.start, b.start) {
                    return Ok(());
                }
                groups.union(a.start, b.start);
            }
            for (left, right) in a.iter().zip(b.iter()) {
                self.share_layout(left, right)?;
            }
        }
        Ok(())
    }

    fn constrain_layout(&mut self, cell: CellId, incoming: Layout) -> Result<()> {
        let root = self.analysis.heap.layout_root_mut(cell);
        match (&self.analysis.heap[root].layout, incoming) {
            (Layout::Unknown, layout) => {
                let numeric = layout == Layout::Numeric;
                self.analysis.heap[root].layout = layout;
                if numeric {
                    self.heap_changed(root);
                }
            }
            (Layout::Slots(a), Layout::Slots(b)) => self.share_fields(*a, b)?,
            (Layout::Cases(_), Layout::Cases(cases)) => {
                for (tag, other) in *cases {
                    self.bind_case(root, &tag, other)?;
                }
            }
            (Layout::Slots(_), Layout::Cases(_)) | (Layout::Cases(_), Layout::Slots(_)) => {
                return pliron::verify_err_noloc!(crate::variants::InvalidVariant);
            }
            _ => {}
        }
        Ok(())
    }

    /// A wider view can introduce earlier tags. Only equal tags share a payload position.
    fn bind_case(&mut self, cell: CellId, tag: &str, other: CellId) -> Result<()> {
        let root = self.analysis.heap.layout_root_mut(cell);
        let layout = &mut self.analysis.heap[root].layout;
        if matches!(layout, Layout::Unknown) {
            *layout = Layout::Cases(Default::default());
        }
        let Layout::Cases(cases) = layout else {
            return pliron::verify_err_noloc!(crate::variants::InvalidVariant);
        };
        if let Some(&known) = cases.get(tag) {
            self.share_layout(known, other)?;
        } else {
            cases.insert(tag.into(), other);
        }
        Ok(())
    }

    fn bind_cases(
        &mut self,
        ctx: &Context,
        cell: CellId,
        ty: TypeHandle,
        fields: Slots,
    ) -> Result<()> {
        let variant = VariantType::of(ctx, ty)?;
        for ((tag, _), field) in variant.payloads().zip(fields.iter()) {
            self.bind_case(cell, tag, field)?;
        }
        Ok(())
    }

    fn bind_object(&mut self, ctx: &Context, cell: CellId, object: ObjectId) -> Result<()> {
        match self.analysis.heap[object].contents {
            Contents::Cases(ty, fields) => self.bind_cases(ctx, cell, ty, fields),
            ref contents => self.constrain_layout(cell, Layout::Slots(contents.slots())),
        }
    }

    /// A read from an empty collection still constrains the physical type of the result.
    fn projected_slots(&mut self, ctx: &Context, cell: CellId) -> Result<Slots> {
        let root = self.analysis.heap.layout_root_mut(cell);
        if let Layout::Slots(fields) = self.analysis.heap[root].layout {
            return Ok(fields);
        }
        let ty = present_type(ctx, self.analysis.heap[cell].ty);
        let fields = match self.recursive_layout(ctx, ty)? {
            Some(fields) => fields,
            None => self.contents(ctx, ty, false)?.slots(),
        };
        self.constrain_layout(root, Layout::Slots(fields))?;
        Ok(fields)
    }

    fn add_object(&mut self, ctx: &Context, cell: CellId, object: ObjectId) -> Result<()> {
        if self.analysis.heap[cell].summarized {
            if self.analysis.heap[cell].objects.contains(object) {
                return Ok(());
            }
            self.bind_object(ctx, cell, object)?;
            self.mark_open(object);
            return Ok(());
        }
        if !self.analysis.heap[cell].objects.insert(object) {
            return Ok(());
        }
        self.bind_object(ctx, cell, object)?;
        if self.analysis.heap[cell].objects.len() > self.limits.max_origins {
            // Existing aliases must also lose precision, including newly arriving objects.
            let ty = self.analysis.heap[cell].ty;
            let summary = self.heap_summary(ctx, ty)?;
            self.open_aliases(cell, Work::OpenObject(summary));
            self.analysis.heap[cell]
                .objects
                .replace_with_single(summary);
            self.analysis.heap[cell].summarized = true;
            self.bind_object(ctx, cell, summary)?;
            self.analysis.summarized_heap_sets += 1;
        }
        self.heap_changed(cell);
        Ok(())
    }

    /// Layout equality is symmetric. Only actual allocations flow from source to destination.
    fn copy_aliases(
        &mut self,
        ctx: &Context,
        from: CellId,
        to: CellId,
        reader: Work,
    ) -> Result<()> {
        if from == to {
            return Ok(());
        }
        self.share_layout(from, to)?;
        let mut aliases = self.aliases(from, reader);
        while let Some(object) = aliases.next(&self.analysis.heap) {
            self.add_object(ctx, to, object)?;
        }
        Ok(())
    }

    pub(super) fn heap_alias(
        &mut self,
        ctx: &Context,
        from_id: usize,
        from: Value,
        to_id: usize,
        to: Value,
        reader: Work,
    ) -> Result<()> {
        if let (Some(from), Some(to)) = (
            self.heap_value(ctx, from_id, from),
            self.heap_value(ctx, to_id, to),
        ) {
            self.copy_aliases(ctx, from, to, reader)?;
        }
        Ok(())
    }

    pub(super) fn seed_heap_parameters(&mut self, ctx: &Context, id: usize) -> Result<()> {
        let body = self.analysis.body(id);
        if !body.external {
            return Ok(());
        }
        for position in 0..body.parameters.len() {
            let parameter = self.analysis.body(id).parameters[position];
            if let Some(cell) = self.heap_value(ctx, id, parameter) {
                let object = self.heap_summary(ctx, parameter.get_type(ctx))?;
                self.add_object(ctx, cell, object)?;
            }
        }
        Ok(())
    }

    pub(super) fn open_object(&mut self, ctx: &Context, object: ObjectId) -> Result<()> {
        self.mark_array_holes(object);
        self.widen_length(object, Range::of(Some(Integer::U32)));
        for cell in self.analysis.heap[object].contents.slots().iter() {
            let ty = self.analysis.heap[cell].ty;
            let integer = Integer::from_type(ctx, crate::types::fulfilled(ctx, ty));
            let mut facts = ValueFacts::numeric(
                integer.map_or(Fact::Original, Fact::Integer),
                Range::of(integer),
            );
            facts.outcome = Outcomes::unknown(ctx, ty);
            facts.regex = Some(crate::RegexShape::default());
            facts.presence = Presence::declared(ctx, ty);
            self.update_slot(cell, facts)?;
            if aggregate(ctx, ty) {
                self.open_aliases(cell, Work::OpenObject(object));
                let summary = self.heap_summary(ctx, ty)?;
                self.add_object(ctx, cell, summary)?;
            }
        }
        Ok(())
    }

    fn mark_array_holes(&mut self, object: ObjectId) {
        if let Contents::Array { holes, readers, .. } = &mut self.analysis.heap[object].contents
            && !*holes
        {
            *holes = true;
            for &reader in readers.iter() {
                self.work.insert(reader);
            }
        }
    }

    fn widen_length(&mut self, object: ObjectId, range: Range) {
        let Contents::Array {
            length, readers, ..
        } = &mut self.analysis.heap[object].contents
        else {
            return;
        };
        if length.advance(range) {
            for &reader in readers.iter() {
                self.work.insert(reader);
            }
        }
    }

    fn grow_array(&mut self, object: ObjectId, index: Option<Range>, reader: Work) {
        let Contents::Array {
            length, readers, ..
        } = &mut self.analysis.heap[object].contents
        else {
            return;
        };
        if index == Some(Range::Bottom) {
            return;
        }
        // A push saturates the upper endpoint as soon as the length is known.
        if index.is_some() || *length == Range::Bottom {
            readers.insert(reader);
        }
        let length = *length;
        let minimum = match length {
            Range::Bounds(bounds) => bounds.lower,
            _ => 0,
        };
        if index.is_some() && !matches!(index, Some(Range::Bounds(range)) if range.upper <= minimum)
        {
            self.analysis.has_array_holes = true;
            self.mark_array_holes(object);
        }
        if let Range::Bounds(length) = length {
            if matches!(index, Some(Range::Bounds(index)) if index.upper < length.lower) {
                return;
            }
            self.widen_length(
                object,
                Range::Bounds(Interval {
                    lower: length.lower,
                    upper: u32::MAX.into(),
                }),
            );
        }
    }

    fn update_slot(&mut self, slot: CellId, incoming: ValueFacts) -> Result<()> {
        let cell = &mut self.analysis.heap[slot];
        if cell.facts.join(incoming, Representation::Storage).0 {
            if cell.facts.domain.needs_lossless_64() {
                self.constrain_layout(slot, Layout::Numeric)?;
            }
            self.heap_changed(slot);
        }
        Ok(())
    }

    fn write_slot(
        &mut self,
        ctx: &Context,
        id: usize,
        slot: CellId,
        value: Value,
        reader: Work,
    ) -> Result<()> {
        self.update_slot(slot, self.analysis.states[id].value(value))?;
        if let Some(from) = self.heap_value(ctx, id, value) {
            self.copy_aliases(ctx, from, slot, reader)?;
        }
        Ok(())
    }
}
