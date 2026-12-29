//! Classification of MIR operations by their heap effect, and their transfer over `HeapFacts`.
use super::*;
use crate::{
    intrinsics::Intrinsic,
    semantics::Mutation,
    semantics::{OperationKind, Projection, Slot},
};

impl Shared {
    pub(super) fn read(ctx: &Context, op: Ptr<Operation>) -> Option<Self> {
        use crate::ResourceAction::{Lookup, Release};
        if Operation::is_op::<crate::GlobalLoadOp>(op, ctx) {
            return global(ctx, op.deref(ctx).get_operand(0)).map(Self::Global);
        }
        if let Some(read) = Operation::get_op::<crate::ExceptionReceiverOp>(op, ctx) {
            let ty = op.deref(ctx).get_result(0).get_type(ctx);
            return Some(Self::Exception(read.site(ctx).0, present_type(ctx, ty)));
        }
        match Operation::get_op::<crate::ResourceOp>(op, ctx)?.action(ctx) {
            Lookup(key) | Release(key) => Some(Self::Resource(key)),
            _ => None,
        }
    }

    fn stored(ctx: &Context, op: Ptr<Operation>, kind: OperationKind) -> Option<(Self, Value)> {
        let operation = op.deref(ctx);
        if kind == OperationKind::Mutate(Mutation::Local) {
            return Some((
                Self::Global(global(ctx, operation.get_operand(0))?),
                operation.get_operand(1),
            ));
        }
        if let Some(hold) = Operation::get_op::<crate::TypedExceptionOp>(op, ctx) {
            let value = operation.get_operand(0);
            return Some((
                Self::Exception(hold.site(ctx).0, value.get_type(ctx)),
                value,
            ));
        }
        match Operation::get_op::<crate::ResourceOp>(op, ctx)?.action(ctx) {
            crate::ResourceAction::Retain(key) => {
                Some((Self::Resource(key), operation.get_operand(0)))
            }
            _ => None,
        }
    }
}

impl Solver {
    fn array_elements(
        &mut self,
        cell: CellId,
        depth: u8,
        reader: Work,
        slots: &mut Vec<CellId>,
    ) -> bool {
        let mut aliases = self.aliases(cell, reader);
        let mut sparse = false;
        while let Some(object) = aliases.next(&self.analysis.heap) {
            let slot = self.analysis.heap[object].contents.slots().start;
            if depth > 1 {
                sparse |= self.array_elements(slot, depth - 1, reader, slots);
            } else {
                if let Contents::Array { holes, readers, .. } =
                    &mut self.analysis.heap[object].contents
                {
                    readers.insert(reader);
                    sparse |= *holes;
                }
                self.analysis.heap[slot].readers.insert(reader);
                slots.push(slot);
            }
        }
        sparse
    }

    /// A read keeps its allocation facts and the numeric representation shared by its layout.
    fn slot_facts(&mut self, slot: CellId, reader: Work) -> ValueFacts {
        let layout = self.analysis.heap.layout_root_mut(slot);
        let heap = &mut self.analysis.heap;
        heap[slot].readers.insert(reader);
        if layout != slot {
            heap[layout].readers.insert(reader);
        }
        let mut facts = heap[slot].facts;
        if heap[layout].layout == Layout::Numeric && !facts.domain.needs_lossless_64() {
            facts.domain = Fact::Numeric;
        }
        facts
    }

    fn copy_slot(&mut self, ctx: &Context, from: CellId, to: CellId, reader: Work) -> Result<()> {
        let facts = self.slot_facts(from, reader);
        self.update_slot(to, facts)?;
        self.copy_aliases(ctx, from, to, reader)
    }

    fn fulfillment(&mut self, ctx: &Context, promise: CellId) -> Result<CellId> {
        let object = self.allocated_object(ctx, promise)?;
        Ok(self.analysis.heap[object].contents.slots().start)
    }

    fn read_projection(
        &mut self,
        ctx: &Context,
        base: CellId,
        position: Slot,
        result: Option<CellId>,
        reader: Work,
    ) -> Result<ValueFacts> {
        let mut aliases = self.aliases(base, reader);
        let mut facts = ValueFacts::default();
        if let Some(result) = result {
            let slot = self.projected_slots(ctx, base)?.at(position);
            self.share_layout(slot, Position::Cell(result.0))?;
        }
        while let Some(object) = aliases.next(&self.analysis.heap) {
            let slot = self.analysis.heap[object].contents.slots().at(position);
            if let Some(result) = result {
                self.copy_aliases(ctx, slot, result, reader)?;
            }
            let value = self.slot_facts(slot, reader);
            facts.join(value, Representation::Storage);
        }
        if result.is_some() {
            facts.domain = Fact::Original;
        }
        Ok(facts)
    }

    pub(in crate::facts) fn heap_call_results(
        &mut self,
        ctx: &Context,
        id: usize,
        index: usize,
        child: usize,
        op: Ptr<Operation>,
    ) -> Result<()> {
        let reader = Work::Operation(id, index);
        for (position, result) in op.deref(ctx).results().enumerate() {
            if let Some(to) = self.heap_value(ctx, id, result)
                && let Some(from) = self.analysis.states[child].results[position].heap
            {
                let to = if Operation::is_op::<crate::AsyncCallOp>(op, ctx) {
                    self.fulfillment(ctx, to)?
                } else {
                    to
                };
                self.copy_aliases(ctx, from, to, reader)?;
            }
        }
        Ok(())
    }

    pub(in crate::facts) fn heap_operation(
        &mut self,
        ctx: &Context,
        id: usize,
        index: usize,
        op: Ptr<Operation>,
        kind: OperationKind,
        has_aggregate: bool,
    ) -> Result<Option<ValueFacts>> {
        let reader = Work::Operation(id, index);
        let operation = op.deref(ctx);
        self.analysis.has_array_holes |= matches!(
            kind,
            OperationKind::Mutate(Mutation::Hole)
                | OperationKind::Intrinsic(Intrinsic::JsonDelete | Intrinsic::JsonReflectDelete)
        );
        if let Some(input) = kind.aliased_operand() {
            let input = operation.get_operand(input);
            if has_aggregate
                && let (Some(from), Some(to)) = (
                    self.heap_value(ctx, id, input),
                    self.heap_value(ctx, id, operation.get_result(0)),
                )
            {
                if matches!(kind, OperationKind::Await | OperationKind::PromiseValue) {
                    self.read_projection(ctx, from, Slot::FIRST, Some(to), reader)?;
                } else {
                    let to = if kind.promise_payload().is_some() {
                        self.fulfillment(ctx, to)?
                    } else {
                        to
                    };
                    self.copy_aliases(ctx, from, to, reader)?;
                }
            }
            return Ok(Some(self.analysis.states[id].value(input)));
        }
        if !has_aggregate {
            return Ok(None);
        }
        let environment = if kind == OperationKind::Intrinsic(Intrinsic::JsonClosure) {
            Some(operation.get_operand(1))
        } else if Operation::is_op::<crate::CallableEnvironmentOp>(op, ctx) {
            Some(operation.get_result(0))
        } else {
            None
        };
        if let Some(value) = environment
            && let Some(place) = self.heap_value(ctx, id, value)
        {
            self.share_layout(place, Position::Environment(value.get_type(ctx)))?;
        }
        if let Some((name, value)) = Shared::stored(ctx, op, kind) {
            if let Some(from) = self.heap_value(ctx, id, value) {
                self.retained.insert(value);
                let to = self.shared_cell(name, value.get_type(ctx));
                self.copy_aliases(ctx, from, to, reader)?;
            }
            return Ok(None);
        }
        if Shared::read(ctx, op).is_some() {
            self.heap_value(ctx, id, operation.get_result(0));
            return Ok(None);
        }
        if Operation::is_op::<crate::JsonCopyOp>(op, ctx) {
            // Decoding creates fresh storage with the declared JSON numeric contract.
            // Ordinary numbers may round; fixed-width integer targets remain exact.
            // The source is read-only and must retain its independently inferred layout.
            let value = operation.get_result(0);
            if let Some(cell) = self.heap_value(ctx, id, value) {
                let object = self.heap_summary(ctx, value.get_type(ctx))?;
                self.add_object(ctx, cell, object)?;
            }
            return Ok(None);
        }
        match kind {
            OperationKind::VariantNew(slot) => {
                let value = operation.get_result(0);
                if let Some(object) = self.heap_allocation(ctx, id, value)?
                    && let Some(slot) = slot
                    && let Some(input) = operation.operands().next()
                    && let Some(from) = self.heap_value(ctx, id, input)
                {
                    let to = self.analysis.heap[object].contents.slots().at(slot);
                    self.copy_aliases(ctx, from, to, reader)?;
                }
            }
            OperationKind::VariantPayload => {
                let base = operation.get_operand(0);
                let result = operation.get_result(0);
                if let Some(from) = self.heap_value(ctx, id, base)
                    && let Some(to) = self.heap_value(ctx, id, result)
                {
                    let view = crate::variant_layout(ctx, base.get_type(ctx))?;
                    let ty = result.get_type(ctx);
                    for (tag, payload) in view.payloads() {
                        if crate::admits_payload(ctx, ty, Some(payload)) {
                            self.bind_case(from, tag, to)?;
                        }
                    }
                    let mut aliases = self.aliases(from, reader);
                    while let Some(object) = aliases.next(&self.analysis.heap) {
                        let Contents::Fields(allocated, fields) =
                            self.analysis.heap[object].contents
                        else {
                            return pliron::verify_err_noloc!(crate::types::InvalidVariant);
                        };
                        let storage = crate::variant_layout(ctx, allocated)?;
                        for ((tag, _), slot) in storage.payloads().zip(fields.iter()) {
                            if view
                                .case(tag)
                                .is_some_and(|payload| crate::admits_payload(ctx, ty, payload))
                            {
                                self.copy_aliases(ctx, slot, to, reader)?;
                            }
                        }
                    }
                }
            }
            OperationKind::Allocate { array } => {
                let value = operation.get_result(0);
                let Some(object) = self.heap_allocation(ctx, id, value)? else {
                    return Ok(None);
                };
                let slots = self.analysis.heap[object].contents.slots();
                if array {
                    let length = operation.get_num_operands() as i128;
                    self.widen_length(
                        object,
                        Range::Bounds(Interval {
                            lower: length,
                            upper: length,
                        }),
                    );
                    for value in operation.operands() {
                        self.write_slot(ctx, id, slots.start, value, reader)?;
                    }
                } else {
                    for (slot, value) in slots.iter().zip(operation.operands()) {
                        self.write_slot(ctx, id, slot, value, reader)?;
                    }
                }
            }
            OperationKind::Project(read @ (Projection::Field(_) | Projection::Element { .. })) => {
                let slot = if let Projection::Field(slot) = read {
                    slot
                } else {
                    Slot::FIRST
                };
                let Some(base) = self.heap_value(ctx, id, operation.get_operand(0)) else {
                    return Ok(None);
                };
                let result = self.heap_value(ctx, id, operation.get_result(0));
                return self
                    .read_projection(ctx, base, slot, result, reader)
                    .map(Some);
            }
            OperationKind::Mutate(
                mutation @ (Mutation::Field { .. }
                | Mutation::Element { .. }
                | Mutation::Truncate
                | Mutation::Hole
                | Mutation::InBoundsElement),
            ) => {
                let Some(base) = self.heap_value(ctx, id, operation.get_operand(0)) else {
                    return Ok(None);
                };
                let mut aliases = self.aliases(base, reader);
                while let Some(object) = aliases.next(&self.analysis.heap) {
                    if let Mutation::Element { index } = mutation {
                        let range = index.map(|index| {
                            self.analysis.states[id].range(operation.get_operand(index))
                        });
                        self.grow_array(object, range, reader);
                    }
                    if mutation == Mutation::Truncate {
                        self.widen_length(object, Range::of(Some(Integer::U32)));
                    }
                    if mutation == Mutation::Hole {
                        self.mark_array_holes(object);
                        let range = self.analysis.states[id].range(operation.get_operand(1));
                        self.grow_array(object, Some(range), reader);
                    }
                    if let Some(value) = mutation.stored_operand() {
                        let position = match mutation {
                            Mutation::Field { slot } => slot,
                            _ => Slot::FIRST,
                        };
                        let slot = self.analysis.heap[object].contents.slots().at(position);
                        self.write_slot(ctx, id, slot, operation.get_operand(value), reader)?;
                    }
                }
            }
            OperationKind::Mutate(Mutation::Extend) | OperationKind::Concat { .. } => {
                let extends = matches!(kind, OperationKind::Mutate(Mutation::Extend));
                let target = if extends {
                    operation.get_operand(0)
                } else {
                    operation.get_result(0)
                };
                if !extends {
                    self.heap_allocation(ctx, id, target)?;
                }
                let Some(target) = self.heap_value(ctx, id, target) else {
                    return Ok(None);
                };
                let mut aliases = self.aliases(target, reader);
                let depth = match kind {
                    OperationKind::Concat { depth } => depth,
                    _ => 1,
                };
                let mut slots = Vec::new();
                let mut sparse = false;
                for source in operation.operands().skip(usize::from(extends)) {
                    if let Some(source) = self.heap_value(ctx, id, source) {
                        sparse |= self.array_elements(source, depth, reader, &mut slots);
                    }
                }
                while let Some(object) = aliases.next(&self.analysis.heap) {
                    if sparse {
                        self.mark_array_holes(object);
                    }
                    let output = self.analysis.heap[object].contents.slots().start;
                    self.analysis.heap[output].readers.insert(reader);
                    for &input in &slots {
                        self.copy_slot(ctx, input, output, reader)?;
                    }
                    if extends {
                        if !slots.is_empty() {
                            self.grow_array(object, None, reader);
                        }
                    } else {
                        self.widen_length(object, Range::of(Some(Integer::U32)));
                    }
                }
            }
            OperationKind::ArrayLength | OperationKind::StringLength => {
                let Some(base) = self.heap_value(ctx, id, operation.get_operand(0)) else {
                    return Ok(None);
                };
                let mut aliases = self.aliases(base, reader);
                while let Some(object) = aliases.next(&self.analysis.heap) {
                    if let Contents::Array { readers, .. } =
                        &mut self.analysis.heap[object].contents
                    {
                        readers.insert(reader);
                    }
                }
                return Ok(Some(ValueFacts::numeric(
                    Fact::Original,
                    self.analysis.heap.length(base),
                )));
            }
            OperationKind::Combine(kind) => {
                let Some(input) = self.heap_value(ctx, id, operation.get_operand(0)) else {
                    return Ok(None);
                };
                let mut aliases = self.aliases(input, reader);
                let result = self
                    .heap_value(ctx, id, operation.get_result(0))
                    .map(|cell| self.fulfillment(ctx, cell))
                    .transpose()?;
                let output = match (kind, result) {
                    (Combinator::Race, _) | (_, None) => None,
                    (_, Some(array)) => Some(self.allocated_object(ctx, array)?),
                };
                let mut facts = ValueFacts::default();
                if kind != Combinator::Race {
                    facts.outcome = Outcomes::FULFILLED;
                }
                while let Some(object) = aliases.next(&self.analysis.heap) {
                    let Contents::Array {
                        element,
                        length,
                        readers,
                        ..
                    } = &mut self.analysis.heap[object].contents
                    else {
                        continue;
                    };
                    readers.insert(reader);
                    let (element, length) = (*element, *length);
                    let element_facts = self.slot_facts(element, reader);
                    facts.outcome = facts.outcome.join(element_facts.outcome);
                    if let Some(object) = output {
                        let slot = self.analysis.heap[object].contents.slots().start;
                        let mut facts = element_facts;
                        facts.outcome = Outcomes::unknown(ctx, self.analysis.heap[slot].ty);
                        self.update_slot(slot, facts)?;
                        if aggregate(ctx, self.analysis.heap[slot].ty) {
                            self.read_projection(ctx, element, Slot::FIRST, Some(slot), reader)?;
                        }
                    } else {
                        facts.join(element_facts, Representation::Storage);
                        if let Some(result) = result {
                            self.read_projection(ctx, element, Slot::FIRST, Some(result), reader)?;
                        }
                    }
                    if let Some(object) = output {
                        self.widen_length(object, length);
                    }
                }
                if kind != Combinator::Race {
                    facts.domain = Fact::Original;
                    facts.range = Range::Unknown;
                }
                return Ok(Some(facts));
            }
            OperationKind::Return => {
                let is_external = self.analysis.body(id).external;
                for (position, value) in operation.operands().enumerate() {
                    if let Some(from) = self.heap_value(ctx, id, value) {
                        if is_external {
                            self.open_aliases(from);
                        }
                        let to = if let Some(to) = self.analysis.states[id].results[position].heap {
                            to
                        } else {
                            let to = self.heap_cell(value.get_type(ctx));
                            self.analysis.states[id].results[position].heap = Some(to);
                            self.notify_callers(id);
                            to
                        };
                        self.copy_aliases(ctx, from, to, reader)?;
                    }
                }
            }
            OperationKind::Intrinsic(Intrinsic::JsonSpread) => {
                if let (Some(to), Some(from)) = (
                    self.heap_value(ctx, id, operation.get_operand(0)),
                    self.heap_value(ctx, id, operation.get_operand(1)),
                ) {
                    self.analysis.heap[to].readers.insert(reader);
                    self.analysis.heap[from].readers.insert(reader);
                    let src_open = self.analysis.heap[from]
                        .objects
                        .iter()
                        .any(|&obj| self.analysis.heap[obj].open);
                    if src_open {
                        self.open_aliases(to);
                    }
                }
            }
            OperationKind::PromisePending => {
                self.heap_allocation(ctx, id, operation.get_result(0))?;
            }
            OperationKind::PromiseSettle(crate::SettleKind::Fulfill) => {
                let dest = operation.get_operand(0);
                let value = operation.get_operand(1);
                if let (Some(promise), Some(from)) = (
                    self.heap_value(ctx, id, dest),
                    self.heap_value(ctx, id, value),
                ) {
                    let mut aliases = self.aliases(promise, reader);
                    while let Some(object) = aliases.next(&self.analysis.heap) {
                        let slot = self.analysis.heap[object].contents.slots().start;
                        if dest.get_type(ctx) == value.get_type(ctx) {
                            self.read_projection(ctx, from, Slot::FIRST, Some(slot), reader)?;
                        } else {
                            self.copy_aliases(ctx, from, slot, reader)?;
                        }
                    }
                }
            }
            OperationKind::Branch
            | OperationKind::VariantTag
            | OperationKind::PresenceTest
            | OperationKind::Absent(_)
            | OperationKind::Stringify
            | OperationKind::Rejected
            | OperationKind::PromiseSettle(crate::SettleKind::Reject)
            | OperationKind::Intrinsic(Intrinsic::PromiseClaim) => {}
            _ => {
                // Unmodelled storage may retain aliases or mutate reachable objects.
                for value in operation.operands() {
                    if let Some(cell) = self.heap_value(ctx, id, value) {
                        self.open_aliases(cell);
                    }
                }
                for value in operation.results() {
                    if let Some(cell) = self.heap_value(ctx, id, value) {
                        let object = self.heap_summary(ctx, value.get_type(ctx))?;
                        self.add_object(ctx, cell, object)?;
                    }
                }
            }
        }
        Ok(None)
    }
}
