//! Class instances and the operations of class definitions.
use super::*;

impl<'h, 'a> Solver<'h, 'a> {
    pub(super) fn request_class_inst(
        &mut self,
        class: ClassId,
        args: &[Ty],
        byte_offset: u32,
        caller: Option<InstanceId>,
    ) -> Result<ClassInstId> {
        let inputs = self.types.tuple(args);
        let args_key = self.arrays.argument_key(self.types, inputs);
        let key = (class, args_key);
        if let Some(&id) = self.class_index.get(&key) {
            self.share_array_layouts(inputs, self.class_insts[id].args);
            return Ok(id);
        }
        let cinfo = self.index.class(class);
        let hir_class = cinfo.declaration;

        let scope = TypeScope {
            declaration: GenericOwner::Class(class),
            arguments: inputs,
        };
        let mut field_loc_buf = Vec::with_capacity(hir_class.fields.len());
        for &(field, annotation) in &cinfo.fields {
            let ty = match field.ty {
                HirType::Any | HirType::Unknown | HirType::Function(_) => Ty::OPEN,
                _ => self.index.substitute(self.types, annotation, &[scope]),
            };
            // Values decide the layout of a field whose annotation admits a function.
            let declared = !self.types.is_open(ty) && !self.types.annotates_function(ty);
            let loc = self.facts.alloc(if declared { ty } else { Ty::BOTTOM });
            if declared {
                self.facts.declare(loc, ty);
            }
            field_loc_buf.push(loc);
        }
        let field_locs = self.field_locs.extend(field_loc_buf);
        let next_idx = self.class_insts.len();
        let emitted_name = if !self.class_insts.iter().any(|c| c.class == class) {
            hir_class.name.clone()
        } else {
            format!("{}__inst_{next_idx}", hir_class.name)
        };

        let cinst_id = self.class_insts.push(ClassInst {
            ty: self.types.named(self.ctx, &emitted_name),
            class,
            args: inputs,
            field_locs,
            initializer: None,
            parent: None,
            boxed: None,
            prototype: None,
            ctor_inst: None,
            emitted_name,
        });
        self.class_index.insert(key, cinst_id);

        self.class_insts[cinst_id].initializer = cinfo
            .field_init
            .map(|template| {
                self.request_instance(
                    InstanceReq::new(template, &[], caller)
                        .receiver(Some(Receiver::Class(cinst_id)))
                        .at(byte_offset),
                )
            })
            .transpose()?;
        if let Some(ctor_tid) = cinfo.ctor {
            let ctor_inst = self.request_instance(
                InstanceReq::new(ctor_tid, args, caller)
                    .receiver(Some(Receiver::Class(cinst_id)))
                    .at(byte_offset),
            )?;
            if let Some(ci) = self.class_insts.get_mut(cinst_id) {
                ci.ctor_inst = Some(ctor_inst);
            }
        }
        Ok(cinst_id)
    }

    /// The class operation `op` of the class `id` at `expr`: its parent, a computed member, a
    /// definition that each evaluation runs, or a reference to its constructor.
    pub(super) fn eval_class_op(
        &mut self,
        s: &mut EvalState<'h>,
        expr: &'h Expr,
        id: ClassId,
        op: hir_compat::ClassOp<'h>,
    ) -> Result<Ty> {
        use hir_compat::ClassOp::*;
        let constructor = self.types.class_constructor(id);
        let mut member = None;
        let result = match op {
            Parent(parent) => {
                self.eval_coerced(s, parent, Ty::DYNAMIC)?;
                self.demand_heritage(s, parent)?;
                Ty::VOID
            }
            Member(key, function, _, _) => {
                let key_ty = self.eval_coerced(s, key, Ty::DYNAMIC)?;
                self.convert_to_primitive(s.inst, key_ty)?;
                let target = self.index.template_of_func(function).ok_or_else(|| {
                    perry_wit_diagnostics::internal!("missing computed class member")
                })?;
                member = Some(self.boxed_arm(target.uncaptured(), s.inst)?);
                Ty::VOID
            }
            Fresh {
                parent,
                captures,
                statics,
            } => {
                // The class holds its static fields as properties, and calls the
                // functions of its static blocks.
                let values: Vec<_> = statics.values().collect();
                self.eval_children_boxing(s, expr, None, &values)?;
                for init in statics.initializers() {
                    if let Some(hir_compat::StaticInit::Block(name)) = init
                        && let Some(template) = self.index.static_method(id, &name)
                    {
                        self.boxed_arm(template.uncaptured(), s.inst)?;
                    }
                }
                for value in captures.iter().chain(parent) {
                    self.eval_coerced(s, value, Ty::DYNAMIC)?;
                }
                if let Some(parent) = parent {
                    self.demand_heritage(s, parent)?;
                }
                Ty::DYNAMIC
            }
            Home(false) => Ty::DYNAMIC,
            Reference | Home(true) => constructor,
        };
        match op {
            Reference => {}
            Parent(_) | Home(false) => {
                if let Some(template) = self.index.class(id).identity_template()
                    && self.facts.dynamic.insert(template.index())
                {
                    self.facts.mark(Fact::Dynamic(template));
                }
            }
            _ => self.make_dynamic(constructor),
        }
        let ctor = self.index.class(id).ctor;
        let args = vec![Ty::DYNAMIC; ctor.map_or(0, |tid| self.index.view(tid).params.len())];
        let class = self.construct_class(id, &args, Vec::new(), 0, Some(s.inst))?;
        self.class_arm(class)?;
        self.record_site(s.inst, expr, SiteResolution::ClassValue(class, member));
        Ok(result)
    }

    /// Demands the check of the parent value of a class unless a global binding names a
    /// built-in constructor. A built-in function that makes no object of its own, as `Number`
    /// makes no `Number` object, is no parent here.
    fn demand_heritage(&mut self, s: &EvalState<'h>, parent: &Expr) -> Result<()> {
        match global_parent(parent) {
            None => self.demand_runtime(s.inst, Runtime::Heritage),
            Some(row) if row.constructible => Ok(()),
            Some(row) => {
                let offset = parent.byte_offset().ok_or_else(|| {
                    perry_wit_diagnostics::internal!("a global binding without an offset")
                })?;
                Err(self.unsupported_global(s, row.key.name(), offset, "a class parent"))
            }
        }
    }
}
