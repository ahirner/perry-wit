use super::{ClassId, Contract, Idx, InstanceId, Kernel, Program, TemplateId, Ty, body::Summary};
use perry_input::{ExportDeclaration, ResourceClasses, Target, Witnesses, wit::WitValue};
use perry_wit_diagnostics::{Diagnostic, Result};

impl Program<'_, '_> {
    pub(super) fn seed<'r>(
        &mut self,
        graph: &mut Kernel,
        roots: Vec<perry_input::SourceWitness<'r>>,
        resources: ResourceClasses<ClassId>,
    ) -> Result<Witnesses<'r, Target<InstanceId>>> {
        if !resources.is_empty() {
            unimplemented!("bind resource lifetime and receiver")
        }
        let roots = roots
            .into_iter()
            .map(|w| {
                w.try_map(|_, t| {
                    t.try_map(|id| {
                        self.index
                            .template_of_func(id)
                            .ok_or_else(|| Diagnostic::internal("missing export template"))
                    })
                })
            })
            .collect::<Result<Vec<_>>>()?;
        self.enter(graph, TemplateId::INIT, None)?;
        roots
            .into_iter()
            .map(|w| w.try_map(|decl, t| t.try_map(|id| self.entry(graph, decl, id))))
            .collect()
    }

    fn entry(
        &mut self,
        graph: &mut Kernel,
        decl: &ExportDeclaration<'_>,
        callee: TemplateId,
    ) -> Result<InstanceId> {
        let mut adapter = Summary::default();
        let contract = match decl {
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
        };
        let dynamic;
        let params = match contract {
            Some(c) => self.types.ty_slice(c.params),
            None => {
                dynamic = vec![Ty::DYNAMIC; self.code[callee.index()].parameters.len()];
                &dynamic
            }
        };
        if !adapter.adapt(self.types, callee, params) {
            return Err(Diagnostic::internal("export exceeds register limit"));
        }
        let id = TemplateId(
            u32::try_from(self.code.len()).map_err(|_| Diagnostic::internal("template limit"))?,
        );
        self.code.push(adapter);
        Ok(graph.enter(id, contract))
    }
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
}
