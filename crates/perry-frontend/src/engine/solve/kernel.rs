use super::{
    ExportRoot, IdxVec, InstanceId, InventoryId, Reader, TemplateId, TypeTable, Value,
    agenda::{Agenda, Input},
    body::{Call, Summary},
    fact::Fact,
    member::{Access, Object, Port},
    property::{Part, Property, Selector},
    specialize::{Frame, Frames},
    transfer::{Element, Evidence, ListResult, Transfer},
};
use crate::engine::{
    relation::{Binding, Call as Connection},
    types::OriginId,
};
use perry_wit_diagnostics::{Diagnostic, Result};
use rustc_hash::FxHashMap;

pub(super) struct Registers {
    places: Vec<InventoryId>,
    receiver: InventoryId,
    pub(super) result: InventoryId,
    thrown: InventoryId,
    escaped: InventoryId,
}

impl Registers {
    pub(super) fn binding(&self) -> Binding<'_, InventoryId> {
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
    pub(super) registers: IdxVec<InstanceId, Registers>,
    pub(super) frames: Frames,
    pub(super) agenda: Agenda,
    undefined: Option<InventoryId>,
    pub(super) rows: Transfer,
    elements: FxHashMap<OriginId, InventoryId>,
}

pub(super) enum Closure<'a> {
    Specialized,
    Guarded(&'a IdxVec<InstanceId, Frame>),
}

pub(super) enum Root {
    List(InstanceId, Element, ListResult),
}

impl Kernel {
    pub(super) fn enter(&mut self, template: TemplateId, code: &Summary) -> Result<InstanceId> {
        let id = self.frames.allocate(template);
        self.install(id, code)?;
        Ok(id)
    }

    pub(super) fn close(
        &mut self,
        code: &IdxVec<TemplateId, Option<Summary>>,
        types: &TypeTable,
    ) -> Result<Closure<'_>> {
        if !self.frames.expand(code) {
            return Err(Diagnostic::internal("invalid direct call graph"));
        }
        if self.frames.guarded {
            return Ok(Closure::Guarded(&self.frames.items));
        }
        for i in self.registers.len()..self.frames.items.len() {
            let id = self.frames.items.id_at(i);
            let template = self.frames.items[id].template;
            self.install(id, code[template].as_ref().unwrap())?;
        }
        for i in 0..self.frames.items.len() {
            let owner = self.frames.items.id_at(i);
            let template = self.frames.items[owner].template;
            let body = code[template].as_ref().unwrap();
            for (j, site) in body.calls.iter().enumerate() {
                let target = self.frames.items[owner].calls[j];
                self.connect(owner, target, site, code[site.callee].as_ref().unwrap())?;
            }
        }
        self.rows.finish(&mut self.agenda, types);
        Ok(Closure::Specialized)
    }

    fn install(&mut self, id: InstanceId, code: &Summary) -> Result<()> {
        let frame = Registers {
            places: (0..code.size).map(|_| self.slot()).collect(),
            receiver: self.slot(),
            result: self.slot(),
            thrown: self.slot(),
            escaped: self.slot(),
        };
        for &(i, v) in &code.constants {
            self.agenda.admit(frame.places[i], Input::Supplied(v));
        }
        for &(i, ty) in &code.allocations {
            let origin = super::Provenance::Object(self.rows.object());
            self.agenda
                .admit(frame.places[i], Input::Supplied(Value { ty, origin }));
        }
        if !self
            .agenda
            .body_effects(&frame.binding(), &code.actions, &code.members)
        {
            return Err(Diagnostic::internal("missing HIR register"));
        }
        let allocated = self.registers.push(frame);
        debug_assert_eq!(allocated, id);
        Ok(())
    }

    fn connect(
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
            caller: self.registers[owner].binding(),
            arguments: &site.arguments,
            receiver: site.receiver,
            spread: site.spread,
            rest: body.rest,
            result: site.result,
            callee: self.registers[target].binding(),
            parameters: &body.parameters,
            undefined,
        };
        if !self.agenda.call(&call) {
            return Err(Diagnostic::internal("missing argument or result register"));
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn finish(&mut self, types: &TypeTable) {
        self.rows.finish(&mut self.agenda, types);
    }

    pub(super) fn object(&mut self) -> OriginId {
        self.rows.object()
    }

    pub(super) fn list_input(&mut self, object: OriginId, source: InventoryId) {
        let access = Access {
            object: Object::Local(object),
            property: Selector::Member(Part::Data, Property::Element),
            port: Port::Write(source),
        };
        self.agenda.push(Fact::Site(access));
        let slot = self.element(object).slot;
        self.agenda.push(Fact::Site(Access {
            port: Port::Read(slot),
            ..access
        }));
    }

    pub(super) fn slot(&mut self) -> InventoryId {
        self.rows.allocate()
    }

    pub(super) fn seed(&mut self, slot: InventoryId, observation: Input) {
        self.agenda.admit(slot, observation);
    }

    pub(super) fn read(&mut self, slot: InventoryId, owner: InstanceId) -> Evidence {
        self.rows.observe(slot, Reader::Body(owner))
    }

    pub(super) fn parameter(&self, owner: InstanceId, code: &Summary, index: usize) -> InventoryId {
        self.registers[owner]
            .parameter(code, index)
            .expect("existing parameter")
    }

    pub(super) fn record_input(
        &mut self,
        object: OriginId,
        name: &str,
        types: &mut TypeTable,
    ) -> InventoryId {
        let source = self.rows.allocate();
        self.agenda.record_field(object, name, source, types);
        source
    }

    pub(super) fn element(&mut self, object: OriginId) -> Element {
        let slot = *self
            .elements
            .entry(object)
            .or_insert_with(|| self.rows.allocate());
        Element { object, slot }
    }

    pub(super) fn root(&mut self, root: Root) -> ExportRoot {
        match root {
            Root::List(owner, cell, result) => self.rows.list_root(owner, cell, result),
        }
    }
}
