use super::{
    ClassId, Idx, InstanceId, Kernel, Program, Slot, TemplateId, Ty, TypeTable, Value,
    agenda::Input, body::Summary, property::Provenance,
};
use super::{
    ExportRoot,
    fact::Fact,
    member::{Access, Object, Port},
    property::{Part, Property, Selector},
    transfer::{Element, ListResult},
};
use crate::engine::relation::OriginId;
use crate::engine::types::WitView;
use perry_input::{ExportDeclaration, ResourceClasses, Target, Witnesses, wit::WitValue};
use perry_wit_diagnostics::Result;
use wit_parser::{Type, TypeDefKind};

impl Program<'_, '_> {
    pub(super) fn seed<'r>(
        &mut self,
        graph: &mut Kernel,
        init: TemplateId,
        roots: Witnesses<'r, Target<TemplateId>>,
        resources: ResourceClasses<ClassId>,
    ) -> Result<Witnesses<'r, Target<InstanceId>>> {
        self.enter(graph, init)?;
        if !resources.is_empty() {
            unimplemented!("bind resource lifetime and receiver")
        }
        roots
            .into_iter()
            .map(|w| w.try_map(|decl, t| t.try_map(|id| self.entry(graph, decl, id))))
            .collect()
    }

    fn entry(
        &mut self,
        graph: &mut Kernel,
        decl: &ExportDeclaration<'_>,
        id: TemplateId,
    ) -> Result<InstanceId> {
        let owner = self.enter(graph, id)?;
        let count = self.code[id.index()].as_ref().unwrap().parameters.len();
        for index in 0..count {
            let code = self.code[id.index()].as_ref().unwrap();
            let slot = graph.parameter(owner, code, index);
            match decl {
                ExportDeclaration::Function(f, _) => match f.function.params.get(index) {
                    Some(param) => self.input(
                        graph,
                        slot,
                        WitValue {
                            resolve: f.resolve,
                            ty: param.ty,
                        },
                    ),
                    None => graph.seed(slot, Input::Omitted),
                },
                ExportDeclaration::Source(_) => graph.seed(
                    slot,
                    Input::Supplied(Value {
                        ty: Ty::DYNAMIC,
                        origin: Provenance::Open,
                    }),
                ),
                ExportDeclaration::Destructor(_) => unimplemented!("resource destructor"),
            }
        }
        Ok(owner)
    }

    fn input(&mut self, graph: &mut Kernel, slot: Slot, value: WitValue<'_>) {
        let value = value.canonical();
        let ty = self.types.wit_type(self.ctx, value, WitView::Reference);
        let kind = match value.ty {
            Type::Id(id) => Some(&value.resolve.types[id].kind),
            _ => None,
        };
        let origin = match kind {
            Some(TypeDefKind::List(element)) => {
                let object = graph.object();
                let child = graph.slot();
                self.input(
                    graph,
                    child,
                    WitValue {
                        ty: *element,
                        ..value
                    },
                );
                graph.list_input(object, child);
                Provenance::Object(object)
            }
            Some(TypeDefKind::Record(record)) => {
                let object = graph.object();
                for field in &record.fields {
                    let child = graph.record_input(object, &field.name, self.types);
                    self.input(
                        graph,
                        child,
                        WitValue {
                            ty: field.ty,
                            ..value
                        },
                    );
                }
                Provenance::Object(object)
            }
            Some(TypeDefKind::Option(item)) => {
                self.input(graph, slot, WitValue { ty: *item, ..value });
                graph.seed(slot, Input::WitNone);
                return;
            }
            None | Some(TypeDefKind::Enum(_)) => Provenance::Scalar,
            _ => unimplemented!("project a compound WIT parameter"),
        };
        graph.seed(slot, Input::Supplied(Value { ty, origin }));
    }
}

pub(super) enum Root {
    List(InstanceId, Element, ListResult),
}

impl Kernel {
    pub(super) fn guarded_roots<'r>(
        self,
        roots: Witnesses<'r, Target<InstanceId>>,
    ) -> Result<Witnesses<'r, Target<TemplateId>>> {
        roots
            .into_iter()
            .map(|w| w.try_map(|_, target| target.try_map(|id| Ok(self.frames.items[id.index()]))))
            .collect()
    }

    pub(super) fn list_input(&mut self, object: OriginId, source: Slot) {
        let access = Access {
            object: Object::Local(object),
            property: Selector::Member(Part::Data, Property::Element),
            port: Port::Write(source),
        };
        self.agenda.push(Fact::Site(access));
    }

    pub(super) fn seed(&mut self, slot: Slot, observation: Input) {
        self.agenda.admit(slot, observation);
    }

    pub(super) fn parameter(&self, owner: InstanceId, code: &Summary, index: usize) -> Slot {
        code.binding(owner).local(code.parameters[index]).unwrap()
    }

    pub(super) fn record_input(
        &mut self,
        object: OriginId,
        name: &str,
        types: &mut TypeTable,
    ) -> Slot {
        let source = self.slot();
        self.agenda.record_field(object, name, source, types);
        source
    }

    pub(super) fn element(&mut self, object: OriginId) -> Element {
        let slot = self.slot();
        self.agenda.push(Fact::Site(Access {
            object: Object::Local(object),
            property: Selector::Member(Part::Data, Property::Element),
            port: Port::Read(slot),
        }));
        Element { object, slot }
    }

    pub(super) fn root(&mut self, root: Root) -> ExportRoot {
        match root {
            Root::List(owner, cell, result) => self.rows.list_root(owner, cell, result),
        }
    }
}
