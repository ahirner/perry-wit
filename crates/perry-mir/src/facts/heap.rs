//! Allocation identities and stable slot facts, independent of physical storage.
//! Writes join into slots, and readers subscribe to slots and possible object identities.
use super::*;
use crate::join::Monotone;
use crate::{
    heap::FieldGetOp,
    intrinsics::Combinator,
    optional::present_type,
    types::{ArrayType, RecordType, VariantType},
};

mod operations;
mod queries;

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

type Readers = SmallSet<Work, 2>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Exposure {
    Local,
    Exposed,
    Summarized,
}

pub(super) struct Cell {
    ty: TypeHandle,
    objects: smallvec::SmallVec<[ObjectId; 2]>,
    exposure: Exposure,
    facts: ValueFacts,
    readers: Readers,
}

pub(super) struct Object {
    contents: Contents,
    open: bool,
}

enum Contents {
    Fields(TypeHandle, Slots),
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
            Self::Fields(_, slots) => *slots,
            Self::Array { element, .. } => Slots {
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
    summaries: HMap<TypeHandle, ObjectId>,
    shared: HMap<Shared, CellId>,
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

    pub fn may_hold_properties(&self, ctx: &Context, array: Value) -> bool {
        self.has_array_properties && !self.keeps_elements(ctx, array)
    }

    /// Whether every possible allocation stays dense, including mutations through aliases.
    pub fn array_is_dense(&self, ctx: &Context, array: Value) -> bool {
        !self.has_array_holes || self.keeps_elements(ctx, array)
    }

    fn keeps_elements(&self, ctx: &Context, array: Value) -> bool {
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

impl Solver {
    fn heap_cell(&mut self, ty: TypeHandle) -> CellId {
        let id = CellId(self.analysis.heap.cells.len());
        self.analysis.heap.cells.push(Cell {
            ty,
            objects: smallvec::SmallVec::new(),
            exposure: Exposure::Local,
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
        if let Some(array) = view.downcast_ref::<ArrayType>() {
            return Ok(Contents::Array {
                element: self.heap_cell(array.element()),
                length: Range::Bottom,
                holes: open,
                readers: Readers::new(),
            });
        }
        let start = CellId(self.analysis.heap.cells.len());
        if let Some(record) = view.downcast_ref::<RecordType>() {
            for &(_, field) in record.fields()? {
                self.heap_cell(field);
            }
        } else if let Some(promise) = view.downcast_ref::<PromiseType>() {
            self.heap_cell(promise.value());
        } else {
            for (_, payload) in VariantType::of(ctx, ty)?.payloads() {
                self.heap_cell(payload);
            }
        }
        let end = self.analysis.heap.cells.len();
        Ok(Contents::Fields(ty, Slots { start, end }))
    }

    fn heap_object(&mut self, ctx: &Context, ty: TypeHandle, open: bool) -> Result<ObjectId> {
        let ty = present_type(ctx, ty);
        let contents = self.contents(ctx, ty, open)?;
        let id = ObjectId(self.analysis.heap.objects.len());
        self.analysis.heap.objects.push(Object {
            contents,
            open: false,
        });
        if open {
            self.analysis.heap.summaries.insert(ty, id);
            self.mark_open(id);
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

    fn open_aliases(&mut self, cell: CellId) {
        if self.analysis.heap[cell].exposure != Exposure::Local {
            return;
        }
        self.analysis.heap[cell].exposure = Exposure::Exposed;
        for i in 0..self.analysis.heap[cell].objects.len() {
            self.mark_open(self.analysis.heap[cell].objects[i]);
        }
    }

    fn add_object(&mut self, ctx: &Context, cell: CellId, object: ObjectId) -> Result<()> {
        let target = &self.analysis.heap[cell];
        let Err(position) = target.objects.binary_search(&object) else {
            return Ok(());
        };
        let exposure = target.exposure;
        if exposure != Exposure::Local {
            self.mark_open(object);
            if exposure == Exposure::Summarized {
                return Ok(());
            }
        }
        let target = &mut self.analysis.heap[cell];
        target.objects.insert(position, object);
        if target.objects.len() > self.limits.max_origins {
            let ty = target.ty;
            let summary = self.heap_summary(ctx, ty)?;
            self.open_aliases(cell);
            let target = &mut self.analysis.heap[cell];
            target.objects = smallvec::smallvec![summary];
            target.exposure = Exposure::Summarized;
            self.analysis.summarized_heap_sets += 1;
        }
        self.heap_changed(cell);
        Ok(())
    }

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
        self.widen_length(object, Range::Bounds(crate::dense_lengths()));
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
            self.update_slot(cell, facts);
            if aggregate(ctx, ty) {
                self.open_aliases(cell);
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
        if index.is_some_and(|index| {
            crate::ArrayKeys::within(index) == crate::ArrayKeys::Numbers
                || !matches!(index, Range::Bounds(index) if index.upper <= minimum)
        }) {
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
                    upper: crate::dense_lengths().upper,
                }),
            );
        }
    }

    fn update_slot(&mut self, slot: CellId, incoming: ValueFacts) {
        let cell = &mut self.analysis.heap[slot];
        if cell.facts.join(incoming, Representation::Stored).0 {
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
        self.update_slot(slot, self.analysis.states[id].value(value));
        if let Some(from) = self.heap_value(ctx, id, value) {
            self.copy_aliases(ctx, from, slot, reader)?;
        }
        Ok(())
    }
}
