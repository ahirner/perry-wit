//! Data-oriented monomorphization and type-inference engine over dense indices.
use self::types::Idx;
pub(crate) type BitSet = bit_set::BitSet<u64>;
pub(crate) mod boundary;
pub(crate) mod builtins;
mod instances;
mod plans;
pub(crate) mod solve;
pub(crate) mod types;

use crate::source::SourceModule;
use boundary::ModuleIndex;
use perry_wit_diagnostics::Result;
use pliron::context::Context;
use types::InstanceId;
use types::TypeTable;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CellInit {
    AtDeclaration,
    Deferred,
    Hoisted,
}

impl CellInit {
    pub(crate) fn admits_undefined(self) -> bool {
        self != Self::AtDeclaration
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Storage {
    ErasedFunction(Option<perry_hir::types::FuncId>),
    Value(types::Ty),
    Boxed { ty: types::Ty, init: CellInit },
    Promise(types::Ty),
}

#[derive(Clone, Copy)]
pub(crate) enum InstanceResult {
    Source,
    Value(types::Ty),
    ErasedFunction,
}

#[derive(Clone, Copy)]
pub(crate) enum NativeParam {
    Value(types::Ty),
    Argument { position: usize, ty: types::Ty },
    Environment(types::FuncIdentity),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct TimerSchedule {
    pub(crate) repeats: bool,
    pub(crate) has_delay: bool,
}

pub(crate) enum NativeBody {
    Property(perry_mir::Intrinsic),
    Resource(crate::hir_compat::Target<types::InstanceId>),
    Settle(perry_mir::SettleKind),
    Helper(solve::HelperSpec),
}

pub(crate) struct NativeFunction {
    pub(crate) name: String,
    pub(crate) params: Vec<NativeParam>,
    pub(crate) result: types::Ty,
    pub(crate) is_async: bool,
    pub(crate) body: NativeBody,
}

#[derive(Clone, Copy)]
pub(crate) enum EnvironmentField {
    Capture {
        local: perry_hir::types::LocalId,
        ty: types::Ty,
        cell: Option<CellInit>,
    },
    Receiver(types::Ty),
    Settler(types::Ty),
    Unit,
}

impl EnvironmentField {
    pub(crate) fn storage(&self) -> Storage {
        match *self {
            Self::Capture { ty, cell, .. } => {
                cell.map_or(Storage::Value(ty), |init| Storage::Boxed { ty, init })
            }
            Self::Receiver(ty) => Storage::Value(ty),
            Self::Settler(ty) => Storage::Promise(ty),
            Self::Unit => Storage::Value(types::Ty::NUMBER),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Environment {
    pub(crate) record: pliron::r#type::TypedHandle<perry_mir::RecordType>,
    pub(crate) fields: types::EnvFieldSpan,
}

#[derive(Default)]
pub(crate) struct CallTargets<T> {
    instances: types::IdxVec<types::InstanceId, Option<T>>,
    helpers: types::IdxVec<types::HelperId, Option<T>>,
}

impl<T: Copy> CallTargets<T> {
    pub(crate) fn bind<U>(&self, f: impl Fn(T) -> Option<U>) -> CallTargets<U> {
        CallTargets {
            instances: self.instances.map(|id| id.and_then(&f)),
            helpers: self.helpers.map(|id| id.and_then(&f)),
        }
    }

    pub(crate) fn instance(&self, id: types::InstanceId) -> Result<T> {
        self.instances[id]
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing emitted instance {id:?}"))
    }

    pub(crate) fn helper(&self, id: types::HelperId) -> Result<T> {
        self.helpers[id]
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing emitted helper {id:?}"))
    }

    pub(crate) fn callee(&self, target: solve::FunctionTarget) -> Result<T> {
        use solve::FunctionTarget::*;
        match target {
            Direct(id) | Closure(id) => self.instance(id),
            Dispatcher(id) | Boxed(id) => self.helper(id),
        }
    }
}

#[derive(Default)]
pub(crate) struct InstancePlans {
    pub(crate) origins: boundary::Origins,
    pub(crate) dispatcher: Option<solve::FunctionTarget>,
    pub(crate) boxed: Vec<(types::BoxedId, solve::DispatchArm)>,
    frames: types::IdxVec<InstanceId, types::LocalPlanSpan>,
    locals: types::Pool<types::LocalPlanSpan, (types::LocalIdx, Storage)>,
    pub(crate) targets: CallTargets<perry_hir::types::FuncId>,
    pub(crate) environment_fields: types::Pool<types::EnvFieldSpan, EnvironmentField>,
    pub(crate) environments: indexmap::IndexMap<types::FuncIdentity, Environment>,
}

pub(crate) struct Specialization<'s> {
    pub(crate) index: &'s ModuleIndex<'s>,
    pub(crate) solved: solve::Solved<'s>,
    pub(crate) bodies: &'s crate::source::InstanceBodies<'s>,
    pub(crate) resources: &'s crate::hir_compat::ResourceClasses<types::ClassInstId>,
    pub(crate) sparse_arrays: bool,
    pub(crate) freezes_objects: bool,
    pub(crate) defines_properties: bool,

    pub(crate) instances: &'s InstancePlans,
}

impl<'s> Specialization<'s> {
    pub(crate) fn template(&self, instance: InstanceId) -> &'s boundary::TemplateView<'s> {
        self.index
            .view(self.solved.state.instances[instance].template)
    }

    /// The live boxed arms that call builtins.
    pub(crate) fn builtin_arms(
        &self,
    ) -> impl Iterator<Item = (types::BoxedId, &'s boundary::Builtin)> + 's {
        let views = &self.index.views;
        self.instances.boxed.iter().filter_map(move |&(id, arm)| {
            match views[arm.identity.template].kind {
                boundary::TemplateKind::Builtin(builtin) => Some((id, builtin)),
                _ => None,
            }
        })
    }

    /// End guards invalidated by a region and its callees.
    pub(crate) fn invalidate_writes<'t>(
        &self,
        owner: InstanceId,
        body: &[perry_hir::ir::Stmt],
        tests: impl IntoIterator<Item = &'t perry_hir::ir::Expr>,
        guards: &mut crate::narrowing::Guards,
    ) {
        let expressions = &self.index.expressions;
        self.index
            .regions
            .of(expressions, body, tests, &mut |region| {
                for write in self.solved.writes.locals(region, owner) {
                    write.invalidate(guards, &self.index.locals);
                }
            });
    }
    pub(crate) fn capture_conversion(
        &self,
        types: &TypeTable,
        frame: InstanceId,
        identity: types::FuncIdentity,
        local: perry_hir::types::LocalId,
        to: types::Ty,
    ) -> Option<solve::ValueCoercion> {
        if !matches!(identity.capture_owner, types::CaptureOwner::Template(..)) {
            return None;
        }
        let local = self.index.locals.index(local)?;
        let owner = types::CaptureOwner::Instance(frame);
        let location = self
            .solved
            .local_location(&self.index.locals, owner, local)?;
        solve::ValueCoercion::into_union(
            types,
            self.solved.state.facts[location],
            to,
            &self.index.capture_free_templates,
            &self.solved.state.facts.escaping,
        )
    }

    pub(crate) fn boxed_function(
        &self,
        owner: InstanceId,
        expr: &perry_hir::ir::Expr,
    ) -> Option<types::BoxedId> {
        use perry_hir::ir::Expr;
        let template = match expr {
            Expr::FuncRef(id) | Expr::Closure { func_id: id, .. } => {
                self.index.template_of_func(*id)?
            }
            _ => self.index.builtin(expr)?,
        };
        let state = &self.solved.state;
        if !state.is_dynamic(template) {
            return None;
        }
        let identity = if matches!(expr, Expr::Closure { .. }) {
            state.closure_identity(self.index, owner, template)
        } else {
            template.uncaptured()
        };
        state.arm_for(identity)
    }

    pub(crate) fn closure_value(
        &self,
        owner: InstanceId,
        id: perry_hir::types::FuncId,
    ) -> Option<types::FuncIdentity> {
        let template = self.index.template_of_func(id)?;
        let boundary::TemplateKind::Closure(index) = self.index.view(template).kind else {
            return None;
        };
        let site = self.solved.site_at(owner, index);
        if self.solved.state.is_dynamic(template)
            || site.resolution.is_some()
            || site.conversion().is_some_and(|c| !c.reads_operand())
        {
            return None;
        }
        let identity = self
            .solved
            .state
            .closure_identity(self.index, owner, template);
        self.instances
            .environments
            .contains_key(&identity)
            .then_some(identity)
    }
}

pub(crate) fn lower_module<'r>(
    ctx: &mut Context,
    mut source: SourceModule<'_>,
    exports: Vec<crate::hir_compat::SourceWitness<'r>>,
    world: &crate::wit::WorldTypes<'_>,
) -> Result<crate::LoweredProgram<'r>> {
    let mut types = TypeTable::new();
    let decls = crate::shapes::Declarations::new(
        ctx,
        &source.declarations.interfaces,
        &source.declarations.type_aliases,
        &source.declarations.imports,
        &source.bodies.classes,
        world,
        &source.locations,
    )?;
    let (mut index, strings) = ModuleIndex::build(
        ctx,
        &source.bodies,
        &source.declarations,
        &source.locations,
        &decls,
        &mut types,
    );
    let resources = std::mem::take(&mut source.resources);
    let (solved, resources, exports) = solve::solve(
        ctx,
        &source,
        (exports, resources),
        (&index, strings),
        &decls,
        &mut types,
    )?;
    let mut records = perry_mir::RecordLayouts::default();
    let (bodies, mut instances, exports) = instances::build(
        &source.bodies,
        &mut source.locations,
        &index,
        &types,
        (&solved, exports),
        (ctx, &mut records),
    )?;
    instances.dispatcher = solved
        .state
        .helpers
        .iter_enumerated()
        .find_map(|(id, helper)| {
            (matches!(helper.spec, solve::HelperSpec::BoxedDispatcher(_))
                && instances.targets.helper(id).is_ok())
            .then_some(solve::FunctionTarget::Boxed(id))
        });
    instances.boxed = solved
        .state
        .boxed
        .iter_enumerated()
        .filter(|(_, arm)| solved.live_instances.contains(arm.target.index()))
        .map(|(id, &arm)| (id, arm))
        .collect();
    let live_templates = || {
        solved
            .state
            .instances
            .iter_enumerated()
            .filter(|(id, _)| solved.live_instances.contains(id.index()))
            .map(|(_, inst)| &index.views[inst.template])
    };
    let freezes_objects = live_templates().any(|view| view.freezes_objects);
    let defines_properties = live_templates().any(|view| view.defines_properties);
    index.mark_globals(&mut instances.origins)?;
    let specialization = Specialization {
        freezes_objects,
        defines_properties,
        index: &index,
        bodies: &bodies,
        resources: &resources,
        sparse_arrays: source.sparse_arrays || solved.state.sparse_writes,
        solved,
        instances: &instances,
    };
    specialization.emitted_uses(&mut source.locations)?;
    crate::lower::program::build_module(
        ctx,
        &source,
        decls,
        specialization,
        exports,
        (types, records),
    )
}

impl<'s> Specialization<'s> {
    pub(crate) fn storage(
        &self,
        owner: InstanceId,
        id: perry_hir::types::LocalId,
    ) -> Option<Storage> {
        let frame = &self.instances.locals[self.instances.frames[owner]];
        plans::lookup(frame, self.index.locals.index(id)?).copied()
    }

    pub(crate) fn local(&self, id: perry_hir::types::LocalId) -> Result<&types::LocalInfo<'s>> {
        Ok(&self.index.locals.rows[self.local_id(id)?])
    }
    fn local_id(&self, id: perry_hir::types::LocalId) -> Result<types::LocalIdx> {
        self.index
            .locals
            .index(id)
            .ok_or_else(|| perry_wit_diagnostics::internal!("unindexed local {id}"))
    }

    pub(crate) fn selected(&self, owner: InstanceId, expr: &perry_hir::ir::Expr) -> Option<usize> {
        let expressions = &self.index.expressions;
        let control = expressions.controls.get(expressions.index(expr)?)?;
        match self.solved.site_at(owner, *control).resolution {
            Some(solve::SiteResolution::Selected(arm)) => Some(arm),
            _ => None,
        }
    }

    pub(crate) fn site(
        &self,
        owner: InstanceId,
        expr: &perry_hir::ir::Expr,
    ) -> Result<solve::SiteEntry> {
        let index =
            self.index.expressions.index(expr).ok_or_else(|| {
                perry_wit_diagnostics::internal!("unindexed HIR expression {expr:?}")
            })?;
        Ok(self.solved.site_at(owner, index))
    }
}

#[cfg(test)]
mod tests {
    use super::types::{TemplateId, Ty, TypeTable};
    use crate::Absence;
    use perry_hir::types::Type as HirType;
    use pliron::context::Context;
    use std::collections::BTreeMap;

    #[test]
    fn type_table_canonical_unions_and_joins() {
        let ctx = Context::new();
        let mut table = TypeTable::new();

        let u1 = table.union(&[Ty::STRING, Ty::NUMBER]);
        let u2 = table.union(&[Ty::NUMBER, Ty::STRING, Ty::NUMBER]);
        assert_eq!(u1, u2);

        let u3 = table.union(&[u1, Ty::VOID]);
        let u4 = table.join(Ty::VOID, u2);
        assert_eq!(u3, u4);

        assert_eq!(table.join(Ty::BOTTOM, Ty::NUMBER), Ty::NUMBER);
        assert_eq!(table.join(Ty::NUMBER, Ty::NEVER), Ty::NUMBER);

        let (defined, abs) = table.strip_nullish(u3);
        assert_eq!(defined, u1);
        assert_eq!(abs, Some(Absence::Undefined));

        let without_undef = table.exclude_absences(u3, Absence::Undefined);
        assert_eq!(without_undef, u1);

        let f1 = table.func(TemplateId::test_id(1).uncaptured());
        let f2 = table.func(TemplateId::test_id(2).uncaptured());
        assert_ne!(f1, f2);

        let a = table.property("a", Ty::NUMBER, false);
        let b = table.property("b", Ty::STRING, false);
        let o1 = table.object(&[b, a], None);
        let o2 = table.object(&[a, b], None);
        assert_ne!(o1, o2);

        let hir_u = HirType::Union(vec![HirType::String, HirType::Number, HirType::Void]);
        let interned = table.intern_hir(&ctx, &hir_u, true);
        assert_eq!(interned, u3);

        // Verify name interning roundtrips cleanly across many distinct identifiers.
        for i in 0..200u32 {
            let name = format!("prop_{i}");
            let id = table.intern_name(&name);
            assert_eq!(table.intern_name(&name), id);
        }
        for i in 0..200u32 {
            let name = format!("prop_{i}");
            let id = table.intern_name(&name);
            assert_eq!(table.name_str(id), name);
        }
    }

    #[test]
    fn engine_resolves_core_generics_storage_and_classes() {
        let empty_sources = BTreeMap::new();
        let empty_foreign = Default::default();
        let samples = [
            (
                "add.ts",
                "function add(a: number, b: number): number { return a + b; } export function run(): number { return add(1, 2); }",
            ),
            (
                "generic.ts",
                "function id<T>(x: T): T { return x; } export function run(): number { return id(42); }",
            ),
            (
                "class.ts",
                "class Box { constructor(value) { this.value = value; } get() { return this.value; } } console.log(new Box(2).get(), new Box('a').get());",
            ),
            (
                "closure.ts",
                "function make() { let v; const set = (s) => { v = s; }; set('hi'); return v.length; } console.log(make());",
            ),
            (
                "destructured_param.js",
                "function area({ w, h }) { return w * h; } function second([, b]) { return b; } console.log(area({ w: 2, h: 3 }), second([1, 2]));",
            ),
        ];
        for (name, src) in samples {
            let mut ctx = Context::new();
            let module = crate::lower_sources(&mut ctx, src, name, &empty_sources, &empty_foreign)
                .unwrap_or_else(|e| panic!("{name} failed: {e}"));
            assert!(
                !perry_mir::functions(pliron::op::Op::get_operation(&module), &ctx).is_empty(),
                "{name}: expected emitted functions or classes"
            );
        }
    }
}
