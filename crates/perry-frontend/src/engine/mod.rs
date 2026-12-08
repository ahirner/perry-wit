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
pub(crate) use plans::BodyOwner;
use pliron::context::Context;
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
    Argument {
        position: usize,
        ty: types::Ty,
    },
    /// The arguments from `position` on, as an array of type `ty`.
    Rest {
        position: usize,
        ty: types::Ty,
    },
    Environment(types::FuncIdentity),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct TimerSchedule {
    pub(crate) repeats: bool,
    pub(crate) has_delay: bool,
}

pub(crate) enum NativeBody {
    Property(perry_mir::Intrinsic),
    /// An export adapter: converts resource handles and the WIT result around a call.
    Export(crate::hir_compat::Target<types::InstanceId>),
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
    /// The own properties of a generator function expression's evaluation, which its function
    /// object and its generator objects share.
    GeneratorProperties,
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
            Self::GeneratorProperties => Storage::Value(types::Ty::DYNAMIC),
            Self::Unit => Storage::Value(types::Ty::NUMBER),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Environment {
    pub(crate) record: pliron::r#type::TypedHandle<perry_mir::RecordType>,
    pub(crate) fields: types::EnvFieldSpan,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ClosureValue {
    pub(crate) identity: types::FuncIdentity,
    pub(crate) conversions: types::CaptureConversionSpan,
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
pub(crate) struct InstancePlans<'s> {
    pub(crate) dispatcher: Option<solve::FunctionTarget>,
    /// The instances of the runtime module's functions that generated code calls.
    pub(crate) runtime: solve::Runtimes<solve::FunctionTarget>,
    /// Per-instance runtime helper demand bitmask, indexed by `InstanceId`.
    pub(crate) instance_runtime_demand: types::IdxVec<types::InstanceId, solve::RuntimeDemand>,
    pub(crate) boxed: Vec<(types::BoxedId, solve::DispatchArm)>,
    pub(crate) dispatch_arms: types::Pool<types::DispatchArmSpan, solve::DispatchArm>,
    decisions: plans::Decisions<'s>,
    pub(crate) targets: CallTargets<perry_hir::types::FuncId>,
    pub(crate) locals: crate::hir_compat::Locals<'s>,
    pub(crate) capture_conversions: types::Pool<
        types::CaptureConversionSpan,
        (perry_hir::types::LocalId, solve::ValueCoercion),
    >,
    pub(crate) environment_fields: types::Pool<types::EnvFieldSpan, EnvironmentField>,
    pub(crate) environments: indexmap::IndexMap<types::FuncIdentity, Environment>,
}

pub(crate) struct Specialization<'s> {
    pub(crate) templates: types::IdxVec<types::TemplateId, boundary::TemplateView<'s>>,
    function_templates: Vec<Option<types::TemplateId>>,
    regions: boundary::Regions,
    writes: solve::WriteEffects,
    pub(crate) bodies: crate::source::InstanceBodies<'s>,
    pub(crate) sparse_arrays: bool,
    pub(crate) freezes_objects: bool,
    pub(crate) reads_function_name: bool,
    pub(crate) reads_function_length: bool,
    pub(crate) uses_global_this: bool,
    reads_prototype: bool,
    observes_integrity: bool,
    /// Whether an error can become a dynamic value ([perry_mir::mark_error_views]).
    pub(crate) error_views: bool,
    pub(crate) reads_to_string_tag: bool,
    /// The built-in members that code observes only as installed, which the initializer
    /// installs without their values.
    pub(crate) present_builtins: Vec<&'static boundary::Builtin>,
    pub(crate) locations: types::IdxVec<types::LocId, types::Ty>,
    pub(crate) dict_reads: BitSet,
    pub(crate) capture_free: BitSet,

    pub(crate) instances: InstancePlans<'s>,
    pub(crate) resources: crate::hir_compat::ResourceClasses<types::ClassInstId>,
}

impl<'s> Specialization<'s> {
    /// Whether the initializer installs the `length` and `name` of the function objects, for
    /// code that reads them.
    pub(crate) fn installs_function_meta(&self) -> bool {
        !self.instances.boxed.is_empty() && (self.reads_function_name || self.reads_function_length)
    }

    /// Whether the initializer freezes the built-in objects, as `node --frozen-intrinsics` does,
    /// which only code that holds one tells apart: it mutates, describes or tests the integrity
    /// of a dynamic value, or calls a built-in method that writes its receiver. Code holds a
    /// built-in object once it reads a prototype, `globalThis` or a built-in member's value.
    pub(crate) fn freezes_intrinsics(&self) -> bool {
        let mut members = self
            .builtin_arms()
            .map(|(_, _, builtin)| builtin)
            .peekable();
        let holds = self.reads_prototype || self.uses_global_this || members.peek().is_some();
        holds && (self.observes_integrity || members.any(|builtin| builtin.writes_receiver()))
    }

    /// Whether the initializer installs built-in objects: built-in members, the prototypes,
    /// `Symbol.toStringTag` values, or the getter and setter of an error's `stack`.
    pub(crate) fn initializes_builtins(&self) -> bool {
        self.builtin_arms().next().is_some()
            || !self.present_builtins.is_empty()
            || self.uses_global_this
            || self.error_views
            || self.reads_to_string_tag
            || (self.instances.runtime)
                .get(solve::Runtime::StackAccessors)
                .is_some()
    }

    /// Keeps the members observed only as installed that need a placeholder: not those installed
    /// with their values, and a constructor's own member only where the constructor holds its
    /// value, the one way code reaches it.
    fn retain_placeholders(&mut self) {
        let valued: Vec<_> = self.builtin_arms().map(|(_, _, builtin)| builtin).collect();
        let holds = |home: boundary::Home| {
            home.constructor().is_none_or(|name| {
                (valued.iter()).any(|b| b.home == boundary::Home::Global && b.key.named(name))
            })
        };
        self.present_builtins.retain(|&present| {
            !valued.iter().any(|&b| std::ptr::eq(b, present))
                && std::iter::once(present.home)
                    .chain(present.also.iter().copied())
                    .all(holds)
        });
    }

    /// The live boxed arms that call builtins.
    pub(crate) fn builtin_arms(
        &self,
    ) -> impl Iterator<Item = (types::BoxedId, solve::DispatchArm, &'s boundary::Builtin)> + '_
    {
        self.instances.boxed.iter().filter_map(|&(id, arm)| {
            match self.templates[arm.identity.template].kind {
                boundary::TemplateKind::Builtin(builtin) => Some((id, arm, builtin)),
                _ => None,
            }
        })
    }

    /// Calls `write` with each local that `owner` assigns while it runs `body` or `tests`.
    pub(crate) fn written<'t>(
        &self,
        owner: BodyOwner,
        body: &[perry_hir::ir::Stmt],
        tests: impl IntoIterator<Item = &'t perry_hir::ir::Expr>,
        mut write: impl FnMut(perry_hir::types::LocalId),
    ) {
        let expressions = self.instances.expressions();
        self.regions.of(expressions, body, tests, &mut |region| {
            self.writes.locals(region, owner).for_each(&mut write);
        });
    }

    /// Calls `write` with each local that the calls `owner` makes at `expr` may assign.
    pub(crate) fn call_written(
        &self,
        owner: BodyOwner,
        expr: &perry_hir::ir::Expr,
        write: impl FnMut(perry_hir::types::LocalId),
    ) {
        if let Some(site) = self.instances.expressions().index(expr) {
            self.writes.call_locals(owner, site).for_each(write);
        }
    }

    pub(crate) fn closure_value(
        &self,
        owner: BodyOwner,
        id: perry_hir::types::FuncId,
    ) -> Option<ClosureValue> {
        let template = self
            .function_templates
            .get(id as usize)
            .copied()
            .flatten()?;
        let boundary::TemplateKind::Closure(index) = self.templates[template].kind else {
            return None;
        };
        self.instances.decisions.site_at(owner, index).environment()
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
    let mut index = ModuleIndex::build(
        ctx,
        &source.bodies,
        &source.declarations,
        &source.locations,
        &decls,
        &mut types,
    );
    let resources = std::mem::take(&mut source.resources);
    let location_types = std::mem::take(&mut index.location_types);
    let (solved, exports) = solve::solve(
        ctx,
        &source,
        (exports, resources),
        &index,
        location_types,
        &decls,
        &mut types,
    )?;
    let mut records = perry_mir::RecordLayouts::default();
    let (bodies, mut instances, exports) = instances::build(
        &source.bodies,
        &mut source.locations,
        &mut index,
        &types,
        (&solved, exports),
        (ctx, &mut records),
    )?;
    drop(solved.inst_sites);
    instances.dispatcher = solved.helpers.iter_enumerated().find_map(|(id, helper)| {
        (matches!(helper.spec, solve::HelperSpec::BoxedDispatcher(_))
            && instances.targets.helper(id).is_ok())
        .then_some(solve::FunctionTarget::Boxed(id))
    });
    instances.runtime = solved.runtime.and_then(|id| {
        solved
            .live_instances
            .contains(id.index())
            .then_some(solve::FunctionTarget::Direct(id))
    });
    instances.instance_runtime_demand = solved.runtime_demand;
    instances.boxed = solved
        .boxed
        .iter_enumerated()
        .filter(|(_, arm)| solved.live_instances.contains(arm.target.index()))
        .map(|(id, &arm)| (id, arm))
        .collect();
    instances.dispatch_arms = solved.dispatch_arms;
    let capture_free = index.capture_free_templates;
    let mut specialization = Specialization {
        resources: solved.resources,
        freezes_objects: solved.instances.iter_enumerated().any(|(id, inst)| {
            solved.live_instances.contains(id.index()) && index.views[inst.template].freezes_objects
        }),
        templates: index.views,
        function_templates: index.functions,
        regions: index.regions,
        writes: solved.writes,
        bodies,
        sparse_arrays: source.sparse_arrays || solved.sparse_writes,
        reads_function_name: solved.reads_function_name,
        reads_function_length: solved.reads_function_length,
        uses_global_this: solved.uses_global_this,
        reads_prototype: solved.reads_prototype,
        observes_integrity: solved.observes_integrity,
        error_views: solved.error_views,
        reads_to_string_tag: solved.reads_to_string_tag,
        present_builtins: solved.present_builtins,
        locations: solved.locations,
        dict_reads: solved.dict_reads,
        capture_free,

        instances,
    };
    specialization.retain_placeholders();
    crate::lower::program::build_module(
        ctx,
        &source.declarations,
        decls,
        &mut source.locations,
        &specialization,
        exports,
        (types, records),
    )
}

impl<'s> InstancePlans<'s> {
    pub(crate) fn expressions(&self) -> &plans::Expressions<'s> {
        &self.decisions.expressions
    }

    pub(crate) fn storage(
        &self,
        owner: BodyOwner,
        id: perry_hir::types::LocalId,
    ) -> Option<Storage> {
        self.decisions.storage(owner, self.locals.index(id)?)
    }

    pub(crate) fn local(&self, id: perry_hir::types::LocalId) -> Result<&types::LocalInfo<'s>> {
        Ok(&self.locals.rows[self.local_id(id)?])
    }
    fn local_id(&self, id: perry_hir::types::LocalId) -> Result<types::LocalIdx> {
        self.locals
            .index(id)
            .ok_or_else(|| perry_wit_diagnostics::internal!("unindexed local {id}"))
    }

    pub(crate) fn selected(&self, owner: BodyOwner, expr: &perry_hir::ir::Expr) -> Option<usize> {
        let expressions = &self.decisions.expressions;
        let control = expressions.controls.get(expressions.index(expr)?)?;
        match self.decisions.site_at(owner, *control).resolution {
            Some(solve::SiteResolution::Selected(arm)) => Some(arm),
            _ => None,
        }
    }

    pub(crate) fn demands_runtime(&self, owner: BodyOwner, function: solve::Runtime) -> bool {
        self.decisions.runtime_demand(owner) & function.bit() != 0
    }

    pub(crate) fn site(
        &self,
        owner: BodyOwner,
        expr: &perry_hir::ir::Expr,
    ) -> Result<solve::SiteEntry> {
        self.decisions
            .site(owner, expr)
            .ok_or_else(|| perry_wit_diagnostics::internal!("unindexed HIR expression {expr:?}"))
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
