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
        let roots = roots
            .into_iter()
            .map(|w| {
                w.try_map(|decl, t| {
                    let contract = self.contract(decl);
                    let observer = if let Some(c) = contract {
                        super::input::accessors::list_observer(
                            &mut self.index,
                            self.ctx,
                            self.types,
                            c.result,
                        )?
                    } else {
                        None
                    };
                    t.try_map(|id| {
                        self.index
                            .template_of_func(id)
                            .map(|id| (id, contract, observer))
                            .ok_or_else(|| Diagnostic::internal("missing export template"))
                    })
                })
            })
            .collect::<Result<Vec<_>>>()?;
        self.enter(graph, TemplateId::INIT)?;
        roots
            .into_iter()
            .map(|w| {
                w.try_map(|_, t| {
                    t.try_map(|(id, contract, observer)| self.entry(graph, contract, id, observer))
                })
            })
            .collect()
    }

    fn contract(&mut self, decl: &ExportDeclaration<'_>) -> Option<Contract> {
        match decl {
            ExportDeclaration::Function(f, _) => {
                let mut boundary = |ty| {
                    self.types.wit_type(
                        self.ctx,
                        WitValue {
                            resolve: f.resolve,
                            ty,
                        },
                    )
                };
                let params: Vec<_> = f.function.params.iter().map(|p| boundary(p.ty)).collect();
                let result = f.function.result.map(boundary).unwrap_or(Ty::VOID);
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
