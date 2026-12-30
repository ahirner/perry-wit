use super::{ClassId, Contract, Frames, Idx, InstanceId, Program, TemplateId, Ty, body::Summary};
use perry_input::{ExportDeclaration, ResourceClasses, Target, Witnesses, wit::WitValue};
use perry_wit_diagnostics::{Diagnostic, Result};

impl Program<'_, '_> {
    pub(super) fn seed<'r>(
        &mut self,
        graph: &mut Frames,
        roots: Vec<perry_input::SourceWitness<'r>>,
        resources: &ResourceClasses<ClassId>,
    ) -> Result<Witnesses<'r, Target<InstanceId>>> {
        if !resources.is_empty() {
            unimplemented!("bind resource lifetime and receiver")
        }
        use crate::engine::types::{Aggregate, TyKind};
        let mut lists = false;
        let roots = roots
            .into_iter()
            .map(|w| {
                w.try_map(|decl, t| {
                    t.try_map(|id| {
                        let id = self
                            .index
                            .template_of_func(id)
                            .ok_or_else(|| Diagnostic::internal("missing export template"))?;
                        let contract = self.contract(decl, id);
                        let list = contract.is_some_and(|c| {
                            matches!(
                                self.types.kind(c.result),
                                TyKind::Fixed(Aggregate::Array(_))
                            )
                        });
                        lists |= list;
                        Ok((id, contract, list))
                    })
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let observer =
            super::input::accessors::prepare(&mut self.index, self.ctx, self.types, lists)?;
        self.enter(graph, TemplateId::INIT)?;
        roots
            .into_iter()
            .map(|w| {
                w.try_map(|_, t| {
                    t.try_map(|(id, contract, list)| {
                        self.entry(graph, contract, id, if list { observer } else { None })
                    })
                })
            })
            .collect()
    }

    fn contract(&mut self, decl: &ExportDeclaration<'_>, id: TemplateId) -> Option<Contract> {
        match decl {
            ExportDeclaration::Function(f, _) => {
                let wire = |ty| WitValue {
                    resolve: f.resolve,
                    ty,
                };
                let mut formals = self
                    .index
                    .view(id)
                    .params
                    .iter()
                    .filter(|p| p.arguments_object.is_none());
                let params: Vec<_> = f
                    .function
                    .params
                    .iter()
                    .map(|p| {
                        let hint = formals.next().map(|p| (&p.ty, p.optional));
                        self.types.wit_input(self.ctx, wire(p.ty), hint)
                    })
                    .collect();
                let result = f
                    .function
                    .result
                    .map(|ty| self.types.wit_type(self.ctx, wire(ty)))
                    .unwrap_or(Ty::VOID);
                Some(Contract {
                    params: self.types.type_list(&params),
                    result,
                })
            }
            ExportDeclaration::Source(_) => None,
            ExportDeclaration::Destructor(_) => unimplemented!("resource destructor"),
        }
    }

    fn entry(
        &mut self,
        graph: &mut Frames,
        contract: Option<Contract>,
        callee: TemplateId,
        observer: Option<TemplateId>,
    ) -> Result<InstanceId> {
        let mut adapter = Summary::default();
        if !adapter.adapt(
            self.types,
            callee,
            observer,
            contract,
            &self.code[callee.index()],
        ) {
            return Err(Diagnostic::internal("export exceeds register limit"));
        }
        let id = TemplateId(
            u32::try_from(self.code.len()).map_err(|_| Diagnostic::internal("template limit"))?,
        );
        self.code.push(adapter);
        Ok(graph.allocate(id))
    }
}
