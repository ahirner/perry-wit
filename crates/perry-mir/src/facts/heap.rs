//! Allocation identities and stable slot facts, independent of physical storage.
//! Writes join into slots, and readers subscribe to slots and possible object identities.
use super::*;
use crate::{
    collections::{ArrayAtOp, ArrayGetOp},
    heap::FieldGetOp,
    intrinsics::Combinator,
    optional::{OptionalCastOp, UnwrapOp, WrapOp, present_type},
    types::{ArrayType, RecordType},
};
use std::collections::{HashMap, HashSet};
use std::ops::Bound::{Excluded, Unbounded};

mod operations;
mod queries;
mod specialize;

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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Layout {
    Unknown,
    Numeric,
    Slots(Slots),
    Link(CellId),
}

pub(super) struct Cell {
    layout: Layout,
    ty: TypeHandle,
    objects: BTreeSet<ObjectId>,
    summarized: bool,
    facts: ValueFacts,
    readers: BTreeSet<Work>,
}

pub(super) struct Object {
    contents: Contents,
    open: bool,
}

enum Contents {
    Record(Slots),
    Promise(CellId),
    Array {
        element: CellId,
        length: Range,
        holes: bool,
        readers: BTreeSet<Work>,
    },
}

impl Contents {
    fn slots(&self) -> Slots {
        match self {
            Self::Record(slots) => *slots,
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
    objects: Vec<Object>,
    summaries: HashMap<TypeHandle, ObjectId>,
    recursive_layouts: HashMap<TypeHandle, Slots>,
    shared: HashMap<Shared, CellId>,
}

/// Whether the aggregate layout of `ty` reaches a recursive layout through its children: one
/// that reaches itself, or one whose fields are not yet resolved.
fn reaches_recursive_layout(ctx: &Context, ty: TypeHandle) -> bool {
    let leaf = |ty| {
        let ty = present_type(ctx, ty);
        (ty, (!aggregate(ctx, ty)).then_some(false))
    };
    crate::types::reaches_cycle(ctx, ty, &leaf, &mut Vec::new(), &mut HashSet::new())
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
                match (range, *length) {
                    (Range::Bottom, range) | (range, Range::Bottom) => range,
                    (Range::Bounds(a), Range::Bounds(b)) => Range::Bounds(Interval {
                        lower: a.lower.min(b.lower),
                        upper: a.upper.max(b.upper),
                    }),
                    _ => Range::Unknown,
                }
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

fn payload(ctx: &Context, mut ty: TypeHandle) -> TypeHandle {
    loop {
        if let Some(inner) = crate::optional::optional_value(ctx, ty) {
            ty = inner;
        } else if let Some(promise) = ty.deref(ctx).downcast_ref::<PromiseType>() {
            ty = promise.value();
        } else {
            return ty;
        }
    }
}

/// The first element of `set` after `previous`, or its first.
fn after(set: &BTreeSet<ObjectId>, previous: Option<ObjectId>) -> Option<ObjectId> {
    let start = previous.map_or(Unbounded, Excluded);
    set.range((start, Unbounded)).next().copied()
}

pub(super) fn aggregate(ctx: &Context, ty: TypeHandle) -> bool {
    let ty = payload(ctx, ty).deref(ctx);
    ty.is::<RecordType>() || ty.is::<ArrayType>()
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
}

impl Solver {
    fn heap_cell(&mut self, ty: TypeHandle) -> CellId {
        let id = CellId(self.analysis.heap.cells.len());
        self.analysis.heap.cells.push(Cell {
            layout: Layout::Unknown,
            ty,
            objects: BTreeSet::new(),
            summarized: false,
            facts: ValueFacts::default(),
            readers: BTreeSet::new(),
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
        if let Some(record) = ty.deref(ctx).downcast_ref::<RecordType>() {
            let start = CellId(self.analysis.heap.cells.len());
            for &(_, field) in record.fields()? {
                self.heap_cell(field);
            }
            Ok(Contents::Record(Slots {
                start,
                end: self.analysis.heap.cells.len(),
            }))
        } else if let Some(promise) = ty.deref(ctx).downcast_ref::<PromiseType>() {
            Ok(Contents::Promise(self.heap_cell(promise.value())))
        } else {
            let array = TypedHandle::<ArrayType>::from_handle(ty, ctx)?;
            Ok(Contents::Array {
                element: self.heap_cell(array.deref(ctx).element()),
                length: Range::Bottom,
                holes: open,
                readers: BTreeSet::new(),
            })
        }
    }

    /// Recursive references have one finite set of positions. Allocations keep their own facts.
    fn recursive_layout(&mut self, ctx: &Context, ty: TypeHandle) -> Result<Option<Slots>> {
        let ty = present_type(ctx, ty);
        if let Some(fields) = self.analysis.heap.recursive_layouts.get(&ty) {
            return Ok(Some(*fields));
        }
        if !reaches_recursive_layout(ctx, ty) {
            return Ok(None);
        }
        let fields = self.contents(ctx, ty, false)?.slots();
        self.analysis.heap.recursive_layouts.insert(ty, fields);
        for slot in fields.iter() {
            if let Some(child) = self.recursive_layout(ctx, self.analysis.heap[slot].ty)? {
                self.constrain_layout(slot, Layout::Slots(child));
            }
        }
        Ok(Some(fields))
    }

    fn heap_object(&mut self, ctx: &Context, ty: TypeHandle, open: bool) -> Result<ObjectId> {
        let ty = present_type(ctx, ty);
        let contents = self.contents(ctx, ty, open)?;
        if let Some(layout) = self.recursive_layout(ctx, ty)? {
            self.share_fields(contents.slots(), layout);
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

    /// Return the next object after `previous` that `cell` may hold. Iterating by position
    /// allows the visitor to grow the set during traversal.
    fn next_object(&self, cell: CellId, previous: Option<ObjectId>) -> Option<ObjectId> {
        after(&self.analysis.heap[cell].objects, previous)
    }

    fn mark_open(&mut self, object: ObjectId) {
        if !self.analysis.heap[object].open {
            self.analysis.heap[object].open = true;
            self.work.insert(Work::OpenObject(object));
        }
    }

    fn open_aliases(&mut self, cell: CellId, reader: Work) {
        self.analysis.heap[cell].readers.insert(reader);
        let mut previous = None;
        while let Some(object) = self.next_object(cell, previous) {
            previous = Some(object);
            self.mark_open(object);
        }
    }

    /// Join physical positions before descending so recursive fields close on the same pair.
    fn share_layout(&mut self, a: CellId, b: CellId) {
        let heap = &mut self.analysis.heap;
        let a = heap.layout_root(a);
        let b = heap.layout_root(b);
        if a == b {
            return;
        }
        let (root, alias) = if a < b { (a, b) } else { (b, a) };
        let other = std::mem::replace(&mut heap[alias].layout, Layout::Link(root));
        self.heap_changed(alias);
        self.constrain_layout(root, other);
    }

    fn share_fields(&mut self, a: Slots, b: Slots) {
        if a != b {
            debug_assert_eq!(a.iter().len(), b.iter().len());
            for (left, right) in a.iter().zip(b.iter()) {
                self.share_layout(left, right);
            }
        }
    }

    fn constrain_layout(&mut self, cell: CellId, incoming: Layout) {
        let root = self.analysis.heap.layout_root(cell);
        match (self.analysis.heap[root].layout, incoming) {
            (Layout::Unknown, layout @ (Layout::Slots(_) | Layout::Numeric)) => {
                self.analysis.heap[root].layout = layout;
                if layout == Layout::Numeric {
                    self.heap_changed(root);
                }
            }
            (Layout::Slots(a), Layout::Slots(b)) => self.share_fields(a, b),
            _ => {}
        }
    }

    /// A read from an empty collection still constrains the physical type of the result.
    fn projected_slots(&mut self, ctx: &Context, cell: CellId) -> Result<Slots> {
        let root = self.analysis.heap.layout_root(cell);
        if let Layout::Slots(fields) = self.analysis.heap[root].layout {
            return Ok(fields);
        }
        let ty = present_type(ctx, self.analysis.heap[cell].ty);
        let fields = match self.recursive_layout(ctx, ty)? {
            Some(fields) => fields,
            None => self.contents(ctx, ty, false)?.slots(),
        };
        self.constrain_layout(root, Layout::Slots(fields));
        Ok(fields)
    }

    fn add_object(&mut self, ctx: &Context, cell: CellId, object: ObjectId) -> Result<()> {
        if self.analysis.heap[cell].objects.contains(&object) {
            return Ok(());
        }
        self.constrain_layout(
            cell,
            Layout::Slots(self.analysis.heap[object].contents.slots()),
        );
        if self.analysis.heap[cell].summarized {
            self.mark_open(object);
            return Ok(());
        }
        self.analysis.heap[cell].objects.insert(object);
        if self.analysis.heap[cell].objects.len() > self.limits.max_origins {
            // Existing aliases must also lose precision, including newly arriving objects.
            let ty = self.analysis.heap[cell].ty;
            let summary = self.heap_summary(ctx, ty)?;
            self.open_aliases(cell, Work::OpenObject(summary));
            let targets = &mut self.analysis.heap[cell];
            targets.objects.clear();
            targets.objects.insert(summary);
            targets.summarized = true;
            self.constrain_layout(
                cell,
                Layout::Slots(self.analysis.heap[summary].contents.slots()),
            );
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
        self.share_layout(from, to);
        self.analysis.heap[from].readers.insert(reader);
        let mut previous = None;
        while let Some(object) = self.next_object(from, previous) {
            previous = Some(object);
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
        let body = &self.analysis.bodies[&self.analysis.keys[id].function];
        if !body.external {
            return Ok(());
        }
        for position in 0..body.parameters.len() {
            let parameter =
                self.analysis.bodies[&self.analysis.keys[id].function].parameters[position];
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
            let integer = Integer::from_type(ctx, payload(ctx, ty));
            let mut facts = ValueFacts::numeric(
                integer.map_or(Fact::Original, Fact::Integer),
                Range::of(integer),
            );
            facts.outcome = Outcomes::unknown(ctx, ty);
            facts.regex = super::RegexOrigin::Other;
            facts.presence = Presence::declared(ctx, ty);
            self.update_slot(ctx, cell, facts);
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
        let joined = length.join(range, Some(Integer::U32));
        if joined != *length {
            *length = joined;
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
        readers.insert(reader);
        if index == Some(Range::Bottom) {
            return;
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

    fn update_slot(&mut self, ctx: &Context, slot: CellId, incoming: ValueFacts) {
        let cell = &mut self.analysis.heap[slot];
        let representation =
            Representation::Storage(Integer::from_type(ctx, payload(ctx, cell.ty)));
        if cell.facts.join(incoming, representation).0 {
            if cell.facts.domain.needs_lossless_64() {
                self.constrain_layout(slot, Layout::Numeric);
            }
            self.heap_changed(slot);
        }
    }

    fn write_slot(
        &mut self,
        ctx: &Context,
        id: usize,
        slot: CellId,
        value: Value,
        reader: Work,
    ) -> Result<()> {
        self.update_slot(ctx, slot, self.analysis.states[id].value(value));
        if let Some(from) = self.heap_value(ctx, id, value) {
            self.copy_aliases(ctx, from, slot, reader)?;
        }
        Ok(())
    }
}
