use super::{
    ExportRoot, IdxVec, InstanceId, InventoryId, Value, Worklist,
    binding::{Actuals, Origin, element_effect},
    property::Provenance,
    subscriptions::Subscriptions,
    transfer::{Element, Evidence, ListResult, Row, Transfer},
};
use crate::engine::{
    relation::{Action, Binding, Flow},
    types::{OriginId, Ty},
};
use rustc_hash::FxHashMap;

#[derive(Default)]
pub(super) struct Kernel {
    rows: Transfer,
    pub(super) readers: Subscriptions,
    pub(super) ready: Worklist,
    objects: IdxVec<OriginId, Origin>,
    elements: FxHashMap<OriginId, InventoryId>,
}

pub(super) struct Effects<'a> {
    pub(super) seeds: &'a [(InventoryId, Value)],
    pub(super) binding: Binding<'a, InventoryId>,
    pub(super) summary: &'a [Action],
}

pub(super) enum Root {
    List(InstanceId, Element, ListResult),
}

impl Kernel {
    pub(super) fn slot(&mut self) -> InventoryId {
        self.rows.rows.push(Row::default())
    }

    pub(super) fn seed(&mut self, slot: InventoryId, observation: Value) {
        self.rows
            .seed(slot, observation, &mut self.readers, &mut self.ready);
    }

    pub(super) fn read(&mut self, slot: InventoryId, owner: InstanceId) -> Evidence {
        self.rows.observe(slot, owner, &mut self.readers)
    }

    pub(super) fn apply(&mut self, effects: Effects<'_>) {
        for &(slot, value) in effects.seeds {
            self.seed(slot, value);
        }
        for &op in effects.summary {
            if !self
                .rows
                .apply_summary(&effects.binding, op, &mut self.readers, &mut self.ready)
            {
                unimplemented!("model widening for an unresolved binding")
            }
        }
    }

    pub(super) fn element(&mut self, object: OriginId) -> Element {
        let slot = *self
            .elements
            .entry(object)
            .or_insert_with(|| self.rows.rows.push(Row::default()));
        Element { object, slot }
    }

    pub(super) fn copy(
        &mut self,
        call: Actuals<'_>,
        dst: OriginId,
        input: Provenance,
        loads: impl Iterator<Item = OriginId>,
    ) -> Option<Ty> {
        let name = |id| self.objects[id];
        let write = element_effect(input, loads.map(name), dst, name)?;
        let pair = call.element_write(write)?;
        let rows = Flow {
            source: self.element(pair.source),
            target: self.element(pair.target),
        };
        self.rows.element_type(
            call,
            write,
            rows,
            call.site.owner,
            &mut self.readers,
            &mut self.ready,
        )
    }

    pub(super) fn root(&mut self, root: Root) -> ExportRoot {
        match root {
            Root::List(owner, cell, result) => {
                self.rows.list_root(owner, cell, result, &mut self.readers)
            }
        }
    }
}
