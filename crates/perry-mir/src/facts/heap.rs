//! Allocation identities and stable slot facts, independent of physical storage.
//! Writes join into slots, and readers subscribe to slots and possible object identities.
use super::*;
use crate::{
    collections::{ArrayAtOp, ArrayGetOp},
    heap::FieldGetOp,
    intrinsics::Combinator,
    optional::{OptionalCastOp, UnwrapOp, WrapOp},
    types::{ArrayType, RecordType},
};
use std::collections::HashSet;
use std::ops::Bound::{Excluded, Unbounded};

mod operations;
mod queries;
mod specialize;

use crate::semantics::OperationKind;

struct Cell {
    ty: TypeHandle,
    objects: BTreeSet<usize>,
    layout_objects: BTreeSet<usize>,
    owner: Option<usize>,
    summarized: bool,
    facts: ValueFacts,
    readers: BTreeSet<Work>,
}

struct Object {
    ty: TypeHandle,
    contents: Contents,
    open: bool,
    /// Its layout reaches itself through its children.
    recursive: bool,
    containers: BTreeSet<usize>,
}

enum Contents {
    Record(Vec<usize>),
    Array {
        element: usize,
        length: Range,
        holes: bool,
        readers: BTreeSet<Work>,
    },
}

impl Contents {
    fn slots(&self) -> &[usize] {
        match self {
            Self::Record(slots) => slots,
            Self::Array { element, .. } => std::slice::from_ref(element),
        }
    }
}

#[derive(Default)]
pub(super) struct HeapFacts {
    cells: Vec<Cell>,
    objects: Vec<Object>,
    summaries: HashMap<TypeHandle, usize>,
    globals: HashMap<Identifier, usize>,
}

/// Whether the aggregate layout of `ty` reaches a recursive layout through its children: one
/// that reaches itself, or one whose fields are not yet resolved.
fn reaches_recursive_layout(ctx: &Context, ty: TypeHandle) -> bool {
    /// Depth-first over `path`; `acyclic` holds layouts already explored without a cycle.
    fn visit(
        ctx: &Context,
        ty: TypeHandle,
        path: &mut Vec<TypeHandle>,
        acyclic: &mut HashSet<TypeHandle>,
    ) -> bool {
        let ty = payload(ctx, ty);
        if !aggregate(ctx, ty) || acyclic.contains(&ty) {
            return false;
        }
        if path.contains(&ty) {
            return true;
        }
        let Some(children) = crate::types::type_children(&*ty.deref(ctx))
            .map(|children| children.collect::<Vec<_>>())
        else {
            return true;
        };
        path.push(ty);
        let cyclic = children
            .into_iter()
            .any(|child| visit(ctx, child, path, acyclic));
        path.pop();
        if !cyclic {
            acyclic.insert(ty);
        }
        cyclic
    }
    visit(ctx, ty, &mut Vec::new(), &mut HashSet::new())
}

impl HeapFacts {
    fn length(&self, base: usize) -> Range {
        self.cells[base]
            .objects
            .iter()
            .fold(Range::Bottom, |range, &object| {
                let Contents::Array { length, .. } = &self.objects[object].contents else {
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
        let cell = &self.heap.cells[base];
        !cell.objects.is_empty()
            && !cell.summarized
            && cell.objects.iter().all(|&object| {
                matches!(
                    self.heap.objects[object].contents,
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
fn after(set: &BTreeSet<usize>, previous: Option<usize>) -> Option<usize> {
    let start = previous.map_or(Unbounded, Excluded);
    set.range((start, Unbounded)).next().copied()
}

pub(super) fn aggregate(ctx: &Context, ty: TypeHandle) -> bool {
    let ty = payload(ctx, ty).deref(ctx);
    ty.is::<RecordType>() || ty.is::<ArrayType>()
}

fn global(ctx: &Context, slot: Value) -> Option<Identifier> {
    Some(Operation::get_op::<crate::GlobalOp>(slot.defining_op()?, ctx)?.name(ctx))
}

impl Solver {
    /// A new cell of type `ty`: a slot of object `owner`, or an SSA value or result.
    fn heap_cell(&mut self, ty: TypeHandle, owner: Option<usize>) -> usize {
        let id = self.analysis.heap.cells.len();
        self.analysis.heap.cells.push(Cell {
            ty,
            objects: BTreeSet::new(),
            layout_objects: BTreeSet::new(),
            owner,
            summarized: false,
            facts: ValueFacts::default(),
            readers: BTreeSet::new(),
        });
        id
    }

    fn heap_value(&mut self, ctx: &Context, id: usize, value: Value) -> Option<usize> {
        let ty = value.get_type(ctx);
        if !aggregate(ctx, ty) {
            return None;
        }
        if let Some(&cell) = self.analysis.states[id].heap_values.get(&value) {
            return Some(cell);
        }
        let cell = if let Some(op) = value.defining_op()
            && Operation::is_op::<crate::GlobalLoadOp>(op, ctx)
            && let Some(name) = global(ctx, op.deref(ctx).get_operand(0))
        {
            self.global_cell(name, ty)
        } else {
            self.heap_cell(ty, None)
        };
        self.analysis.states[id].heap_values.insert(value, cell);
        Some(cell)
    }

    fn global_cell(&mut self, name: Identifier, ty: TypeHandle) -> usize {
        if let Some(&cell) = self.analysis.heap.globals.get(&name) {
            return cell;
        }
        let cell = self.heap_cell(ty, None);
        self.analysis.heap.globals.insert(name, cell);
        cell
    }

    fn heap_object(&mut self, ctx: &Context, ty: TypeHandle, open: bool) -> Result<usize> {
        let id = self.analysis.heap.objects.len();
        let ty = payload(ctx, ty);
        let shape = ty.deref(ctx);
        let contents = if let Some(record) = shape.downcast_ref::<RecordType>() {
            Contents::Record(
                record
                    .fields()?
                    .iter()
                    .map(|&(_, ty)| self.heap_cell(ty, Some(id)))
                    .collect(),
            )
        } else {
            let array = TypedHandle::<ArrayType>::from_handle(ty, ctx)?;
            Contents::Array {
                element: self.heap_cell(array.deref(ctx).element(), Some(id)),
                length: Range::Bottom,
                holes: open,
                readers: BTreeSet::new(),
            }
        };
        let slots = contents.slots().len();
        self.analysis.heap.objects.push(Object {
            ty,
            contents,
            open,
            recursive: reaches_recursive_layout(ctx, ty),
            containers: BTreeSet::new(),
        });
        for index in 0..slots {
            let slot = self.analysis.heap.objects[id].contents.slots()[index];
            if payload(ctx, self.analysis.heap.cells[slot].ty) == ty {
                self.add_layout_object(slot, id);
            }
        }
        if open {
            // Reserve the identity before the queued work follows recursive schema edges.
            self.analysis.heap.summaries.insert(ty, id);
            self.work.insert(Work::OpenObject(id));
        }
        Ok(id)
    }

    fn heap_summary(&mut self, ctx: &Context, ty: TypeHandle) -> Result<usize> {
        let ty = payload(ctx, ty);
        match self.analysis.heap.summaries.get(&ty) {
            Some(&id) => Ok(id),
            None => self.heap_object(ctx, ty, true),
        }
    }

    fn heap_allocation(&mut self, ctx: &Context, id: usize, value: Value) -> Result<Option<usize>> {
        let Some(cell) = self.heap_value(ctx, id, value) else {
            return Ok(None);
        };
        let object = match self.analysis.heap.cells[cell].objects.first() {
            Some(&object) => object,
            None => {
                let object = self.heap_object(ctx, value.get_type(ctx), false)?;
                self.add_object(ctx, cell, object)?;
                object
            }
        };
        Ok(Some(object))
    }

    fn heap_changed(&mut self, cell: usize) {
        for &reader in &self.analysis.heap.cells[cell].readers {
            self.work.insert(reader);
        }
    }

    /// Return the next object after `previous` that `cell` may hold. Iterating by position
    /// allows the visitor to grow the set during traversal.
    fn next_object(&self, cell: usize, previous: Option<usize>) -> Option<usize> {
        after(&self.analysis.heap.cells[cell].objects, previous)
    }

    /// As [Self::next_object], over the objects whose layout `cell` shares.
    fn next_layout_object(&self, cell: usize, previous: Option<usize>) -> Option<usize> {
        after(&self.analysis.heap.cells[cell].layout_objects, previous)
    }

    /// Opens `object` once: its slots become unknown and every cell holding it is reconciled.
    fn mark_open(&mut self, object: usize) {
        if !self.analysis.heap.objects[object].open {
            self.analysis.heap.objects[object].open = true;
            self.work.insert(Work::OpenObject(object));
            self.reconcile_containers(object);
        }
    }

    /// Queues reconciliation of every cell whose layout may include `object`.
    fn reconcile_containers(&mut self, object: usize) {
        for &container in &self.analysis.heap.objects[object].containers {
            self.work.insert(Work::ReconcileCell(container));
        }
    }

    /// Queues reconciliation of the cells holding the object that owns slot `cell`.
    fn reconcile_owner(&mut self, cell: usize) {
        if let Some(owner) = self.analysis.heap.cells[cell].owner {
            self.reconcile_containers(owner);
        }
    }

    fn open_aliases(&mut self, cell: usize, reader: Work) {
        self.analysis.heap.cells[cell].readers.insert(reader);
        let mut previous = None;
        while let Some(object) = self.next_object(cell, previous) {
            previous = Some(object);
            self.mark_open(object);
        }
    }

    fn add_layout_object(&mut self, cell: usize, object: usize) {
        if self.analysis.heap.cells[cell].layout_objects.insert(object) {
            self.analysis.heap.objects[object].containers.insert(cell);
            self.work.insert(Work::ReconcileCell(cell));
            self.reconcile_owner(cell);
            self.heap_changed(cell);
        }
    }

    fn add_object(&mut self, ctx: &Context, cell: usize, object: usize) -> Result<()> {
        self.add_layout_object(cell, object);
        if self.analysis.heap.cells[cell].objects.contains(&object) {
            return Ok(());
        }
        if self.analysis.heap.cells[cell].summarized {
            self.mark_open(object);
            return Ok(());
        }
        self.analysis.heap.cells[cell].objects.insert(object);
        if self.analysis.heap.cells[cell].objects.len() > self.limits.max_origins {
            // Existing aliases must also lose precision, including newly arriving objects.
            let ty = self.analysis.heap.cells[cell].ty;
            let summary = self.heap_summary(ctx, ty)?;
            self.open_aliases(cell, Work::OpenObject(summary));
            let targets = &mut self.analysis.heap.cells[cell];
            targets.objects.clear();
            targets.objects.insert(summary);
            targets.layout_objects.insert(summary);
            targets.summarized = true;
            self.analysis.heap.objects[summary].containers.insert(cell);
            self.analysis.summarized_heap_sets += 1;
            self.work.insert(Work::ReconcileCell(cell));
            self.reconcile_owner(cell);
        }
        self.heap_changed(cell);
        Ok(())
    }

    fn copy_aliases(&mut self, ctx: &Context, from: usize, to: usize, reader: Work) -> Result<()> {
        if from == to {
            return Ok(());
        }
        self.analysis.heap.cells[from].readers.insert(reader);
        let mut previous = None;
        while let Some(object) = self.next_layout_object(from, previous) {
            previous = Some(object);
            if self.analysis.heap.cells[from].objects.contains(&object) {
                self.add_object(ctx, to, object)?;
            } else {
                self.add_layout_object(to, object);
            }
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

    pub(super) fn open_object(&mut self, ctx: &Context, object: usize) -> Result<()> {
        self.mark_array_holes(object);
        self.widen_length(object, Range::of(Some(Integer::U32)));
        for position in 0..self.analysis.heap.objects[object].contents.slots().len() {
            let cell = self.analysis.heap.objects[object].contents.slots()[position];
            let ty = self.analysis.heap.cells[cell].ty;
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

    fn mark_array_holes(&mut self, object: usize) {
        if let Contents::Array { holes, readers, .. } =
            &mut self.analysis.heap.objects[object].contents
            && !*holes
        {
            *holes = true;
            for &reader in readers.iter() {
                self.work.insert(reader);
            }
        }
    }

    fn widen_length(&mut self, object: usize, range: Range) {
        let Contents::Array {
            length, readers, ..
        } = &mut self.analysis.heap.objects[object].contents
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

    fn grow_array(&mut self, object: usize, index: Option<Range>, reader: Work) {
        let Contents::Array {
            length, readers, ..
        } = &mut self.analysis.heap.objects[object].contents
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

    fn update_slot(&mut self, ctx: &Context, slot: usize, incoming: ValueFacts) {
        let cell = &mut self.analysis.heap.cells[slot];
        let old = cell.facts.domain;
        let representation =
            Representation::Storage(Integer::from_type(ctx, payload(ctx, cell.ty)));
        if cell.facts.join(incoming, representation).0 {
            let reconcile = old != cell.facts.domain && cell.facts.domain.needs_lossless_64();
            self.heap_changed(slot);
            if reconcile {
                self.reconcile_owner(slot);
            }
        }
    }

    fn write_slot(
        &mut self,
        ctx: &Context,
        id: usize,
        slot: usize,
        value: Value,
        reader: Work,
    ) -> Result<()> {
        self.update_slot(ctx, slot, self.analysis.states[id].value(value));
        if let Some(from) = self.heap_value(ctx, id, value) {
            self.copy_aliases(ctx, from, slot, reader)?;
        }
        Ok(())
    }

    /// Unifies the layouts of the objects a cell may hold: once one is open every one opens,
    /// numeric slots widen to agree, and nested layouts merge slot by slot.
    pub(super) fn reconcile_cell(&mut self, ctx: &Context, cell: usize) {
        let summarized = self.analysis.heap.cells[cell].summarized;
        // Copied: reconciling slots may insert into this cell's own layout through recursion.
        let objects: Vec<usize> = self.analysis.heap.cells[cell]
            .layout_objects
            .iter()
            .copied()
            .collect();
        if objects.is_empty() {
            return;
        }
        if summarized
            || objects
                .iter()
                .any(|&obj| self.analysis.heap.objects[obj].open)
        {
            for &obj in &objects {
                self.mark_open(obj);
            }
        }
        if objects
            .iter()
            .any(|&id| self.analysis.heap.objects[id].recursive)
        {
            self.link_recursive_slots(ctx, cell, &objects);
        }
        if objects.len() <= 1 {
            return;
        }
        let slot_count = self.analysis.heap.objects[objects[0]]
            .contents
            .slots()
            .len();
        for index in 0..slot_count {
            let slots: Vec<usize> = objects
                .iter()
                .filter_map(|&object| {
                    let contents = &self.analysis.heap.objects[object].contents;
                    contents.slots().get(index).copied()
                })
                .collect();
            self.reconcile_slot_group(ctx, &slots);
        }
    }

    fn link_recursive_slots(&mut self, ctx: &Context, cell: usize, objects: &[usize]) {
        // The objects and, transitively, the owners of every cell that may hold one of them.
        let heap = &self.analysis.heap;
        let roots = objects.iter().copied().chain(heap.cells[cell].owner);
        let ancestors: BTreeSet<usize> = crate::reachable(roots, |object| {
            heap.objects[object]
                .containers
                .iter()
                .filter_map(|&container| heap.cells[container].owner)
        })
        .into_iter()
        .collect();
        // Nested slots of a recursive layout may hold their ancestors: link them, then descend.
        let mut visited: BTreeSet<usize> = objects.iter().copied().collect();
        let mut pending = objects.to_vec();
        while let Some(object) = pending.pop() {
            // Linking changes facts and container membership, not an object's slots.
            for index in 0..self.analysis.heap.objects[object].contents.slots().len() {
                let slot = self.analysis.heap.objects[object].contents.slots()[index];
                let slot_ty = payload(ctx, self.analysis.heap.cells[slot].ty);
                for &ancestor in &ancestors {
                    if self.analysis.heap.objects[ancestor].ty == slot_ty {
                        self.add_layout_object(slot, ancestor);
                    }
                }
                let nested = &self.analysis.heap.cells[slot].layout_objects;
                pending.extend(nested.iter().filter(|&&nested| visited.insert(nested)));
            }
        }
    }

    pub(super) fn reconcile_slot_group(&mut self, ctx: &Context, slots: &[usize]) {
        let cells = &self.analysis.heap.cells;
        let lossless = slots
            .iter()
            .any(|&slot| cells[slot].facts.domain.needs_lossless_64());
        let summarized = slots.iter().any(|&slot| cells[slot].summarized);
        let children: BTreeSet<usize> = slots
            .iter()
            .flat_map(|&slot| cells[slot].layout_objects.iter().copied())
            .collect();
        // Once any slot of the group is lossless, every slot widens to agree.
        if lossless {
            for &slot in slots {
                if !self.analysis.heap.cells[slot]
                    .facts
                    .domain
                    .needs_lossless_64()
                {
                    self.update_slot(
                        ctx,
                        slot,
                        ValueFacts::numeric(Fact::Numeric, Range::Unknown),
                    );
                }
            }
        }
        if summarized {
            for &child in &children {
                self.mark_open(child);
            }
        }
        for &slot in slots {
            for &child in &children {
                self.add_layout_object(slot, child);
            }
        }
    }
}
