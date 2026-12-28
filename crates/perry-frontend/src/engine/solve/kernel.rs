use super::{
    ExportRoot, IdxVec, InstanceId, InventoryId, Reader, TemplateId, TypeTable, Value, Worklist,
    binding::{Actuals, Origin, element_effect},
    input::{Call, Summary},
    member::{Access, Object, Port},
    property::{Part, Property, Provenance, Selector},
    subscriptions::Subscriptions,
    transfer::{
        Effects, Element, Evidence, History, Input, ListResult, Observations, Row, Rules, Transfer,
    },
};
use crate::engine::{
    relation::{Binding, Call as Connection, Flow},
    types::{OriginId, Ty},
};
use perry_wit_diagnostics::{Diagnostic, Result};
use rustc_hash::FxHashMap;

pub(super) struct Frame {
    pub(super) template: TemplateId,
    parent: Option<InstanceId>,
    places: Vec<InventoryId>,
    receiver: InventoryId,
    pub(super) result: InventoryId,
    thrown: InventoryId,
    escaped: InventoryId,
    pub(super) calls: Vec<InstanceId>,
}

impl Frame {
    fn binding(&self) -> Binding<'_, InventoryId> {
        Binding {
            places: &self.places,
            receiver: self.receiver,
            result: self.result,
            thrown: self.thrown,
            escaped: self.escaped,
        }
    }

    pub(super) fn parameter(&self, code: &Summary, index: usize) -> Option<InventoryId> {
        code.parameters.get(index).map(|&at| self.places[at])
    }
}

#[derive(Default)]
pub(super) struct Kernel {
    pub(super) frames: IdxVec<InstanceId, Frame>,
    history: History,
    observations: Observations,
    constants: Vec<(InventoryId, Value)>,
    undefined: Option<InventoryId>,
    pub(super) rows: Transfer,
    pub(super) readers: Subscriptions,
    pub(super) ready: Worklist,
    objects: IdxVec<OriginId, Origin>,
    elements: FxHashMap<OriginId, InventoryId>,
}

pub(super) enum Root {
    List(InstanceId, Element, ListResult),
}

impl Kernel {
    pub(super) fn enter(
        &mut self,
        template: TemplateId,
        parent: Option<InstanceId>,
        code: &Summary,
    ) -> Result<InstanceId> {
        let mut ancestor = parent;
        while let Some(id) = ancestor {
            let outer = &self.frames[id];
            if outer.template == template {
                return Ok(id);
            }
            ancestor = outer.parent;
        }
        let frame = Frame {
            template,
            parent,
            places: (0..code.size).map(|_| self.slot()).collect(),
            receiver: self.slot(),
            result: self.slot(),
            thrown: self.slot(),
            escaped: self.slot(),
            calls: Vec::with_capacity(code.calls.len()),
        };
        self.constants.clear();
        self.constants
            .extend(code.constants.iter().map(|&(i, v)| (frame.places[i], v)));
        let body = Effects {
            seeds: &self.constants,
            rules: Rules::Body(frame.binding(), &code.actions),
        };
        if !self.rows.apply(body, &mut self.readers, &mut self.ready) {
            return Err(Diagnostic::internal("missing HIR register"));
        }
        let id = self.frames.push(frame);
        self.ready.insert(Reader::Body(id));
        Ok(id)
    }

    pub(super) fn connect(
        &mut self,
        owner: InstanceId,
        target: InstanceId,
        site: &Call,
        body: &Summary,
    ) -> Result<()> {
        let undefined = if let Some(slot) = self.undefined {
            slot
        } else {
            let slot = self.slot();
            self.seed(slot, Input::Omitted);
            self.undefined = Some(slot);
            slot
        };
        let call = Connection {
            caller: self.frames[owner].binding(),
            arguments: &site.arguments,
            receiver: None,
            result: site.result,
            callee: self.frames[target].binding(),
            parameters: &body.parameters,
            undefined,
        };
        let batch = Effects {
            seeds: &[],
            rules: Rules::Call(call),
        };
        if !self.rows.apply(batch, &mut self.readers, &mut self.ready) {
            return Err(Diagnostic::internal("missing argument or result register"));
        }
        self.frames[owner].calls.push(target);
        Ok(())
    }

    pub(super) fn members(
        &mut self,
        owner: InstanceId,
        code: &Summary,
        types: &TypeTable,
    ) -> Result<()> {
        let b = self.frames[owner].binding();
        for &m in &code.members {
            self.rows
                .resolve(owner, m, &b, &mut self.readers, &mut self.observations)
                .ok_or_else(|| Diagnostic::internal("missing member operand"))?;
            for &access in &self.observations.accesses {
                self.rows.register(
                    &mut self.history,
                    access,
                    types,
                    &mut self.readers,
                    &mut self.ready,
                );
            }
        }
        Ok(())
    }

    pub(super) fn object(&mut self) -> OriginId {
        self.history.objects.push(Vec::new())
    }

    pub(super) fn field(
        &mut self,
        object: OriginId,
        name: Property,
        source: InventoryId,
        types: &TypeTable,
    ) {
        let access = Access {
            object: Object::Local(object),
            property: Selector::Member(Part::Data, name),
            port: Port::Write(source),
        };
        self.rows.register(
            &mut self.history,
            access,
            types,
            &mut self.readers,
            &mut self.ready,
        );
        if name == Property::Element {
            let slot = self.element(object).slot;
            self.rows.register(
                &mut self.history,
                Access {
                    port: Port::Read(slot),
                    ..access
                },
                types,
                &mut self.readers,
                &mut self.ready,
            );
        }
    }

    pub(super) fn slot(&mut self) -> InventoryId {
        self.rows.rows.push(Row::default())
    }

    pub(super) fn seed(&mut self, slot: InventoryId, observation: Input) {
        self.rows
            .admit(slot, observation, &mut self.readers, &mut self.ready);
    }

    pub(super) fn read(&mut self, slot: InventoryId, owner: InstanceId) -> Evidence {
        self.rows.observe(slot, owner, &mut self.readers)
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
