use super::{
    ClassId, InstanceId, InventoryId, Kernel, Program, TemplateId, Ty, Value,
    property::Provenance,
    transfer::{Input, WitField},
};
use crate::{
    engine::types::WitView,
    hir_compat::{ExportDeclaration, ResourceClasses, Target, Witnesses},
    wit::WitValue,
};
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
        self.enter(graph, init, None)?;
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
        let owner = self.enter(graph, id, None)?;
        let count = self.code[id].as_ref().unwrap().parameters.len();
        for index in 0..count {
            let code = self.code[id].as_ref().unwrap();
            let slot = graph.frames[owner].parameter(code, index).unwrap();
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
                        origin: Provenance::UNKNOWN,
                    }),
                ),
                ExportDeclaration::Destructor(_) => unimplemented!("resource destructor"),
            }
        }
        Ok(owner)
    }

    fn input(&mut self, graph: &mut Kernel, slot: InventoryId, value: WitValue<'_>) {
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
                graph.list_input(object, child, self.types);
                Provenance::one(object)
            }
            Some(TypeDefKind::Record(record)) => {
                let object = graph.object();
                for field in &record.fields {
                    let child = graph.slot();
                    self.input(
                        graph,
                        child,
                        WitValue {
                            ty: field.ty,
                            ..value
                        },
                    );
                    graph.rows.record_field(
                        &mut graph.history,
                        WitField {
                            object,
                            name: &field.name,
                            source: child,
                        },
                        self.types,
                        &mut graph.readers,
                        &mut graph.ready,
                    );
                }
                Provenance::one(object)
            }
            Some(TypeDefKind::Option(item)) => {
                self.input(graph, slot, WitValue { ty: *item, ..value });
                graph.seed(slot, Input::WitNone);
                return;
            }
            None | Some(TypeDefKind::Enum(_)) => Provenance::EMPTY,
            _ => unimplemented!("project a compound WIT parameter"),
        };
        graph.seed(slot, Input::Supplied(Value { ty, origin }));
    }
}
