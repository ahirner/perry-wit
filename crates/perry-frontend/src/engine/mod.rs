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
use perry_hir::types::FuncId;
use perry_wit_diagnostics::Result;
pub(crate) use plans::BodyOwner;
use pliron::context::Context;
use types::TypeTable;

fn fresh_func_id(last: &mut FuncId) -> Result<FuncId> {
    *last = last
        .checked_add(1)
        .ok_or_else(|| perry_wit_diagnostics::Diagnostic::internal("function identifier limit"))?;
    Ok(*last)
}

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
    UnusedArgument,
    ErasedFunction(Option<FuncId>),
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
    Settle {
        kind: perry_mir::SettleKind,
        reject_payload: Option<types::Ty>,
    },
    BoxedDispatcher,
    Dispatcher(solve::Dispatcher),
    Reaction(solve::PromiseReaction),
    Timer(TimerSchedule, solve::CallTarget),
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
    ClassEnvironment(types::ClassId),
    Settler(types::Ty),
    /// The own properties of a generator function expression's evaluation, which its function
    /// object and its generator objects share.
    GeneratorProperties(builtins::GeneratorKind),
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
            Self::ClassEnvironment(_) | Self::GeneratorProperties(_) => {
                Storage::Value(types::Ty::DYNAMIC)
            }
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
    helpers: std::collections::BTreeMap<solve::HelperId, T>,
}

impl<T: Copy> CallTargets<T> {
    pub(crate) fn bind<U>(&self, f: impl Fn(T) -> Option<U>) -> CallTargets<U> {
        CallTargets {
            instances: self.instances.map(|id| id.and_then(&f)),
            helpers: self
                .helpers
                .iter()
                .filter_map(|(&id, &target)| Some((id, f(target)?)))
                .collect(),
        }
    }

    pub(crate) fn instance(&self, id: types::InstanceId) -> Result<T> {
        self.instances[id]
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing emitted instance {id:?}"))
    }

    pub(crate) fn has_boxed_dispatcher(&self) -> bool {
        self.helpers.contains_key(&solve::HelperId::Boxed)
    }

    pub(crate) fn helper(&self, id: solve::HelperId) -> Result<T> {
        self.helpers
            .get(&id)
            .copied()
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing emitted helper {id:?}"))
    }

    pub(crate) fn callee(&self, target: solve::FunctionTarget) -> Result<T> {
        use solve::FunctionTarget::*;
        match target {
            Direct(id) | Closure(id) => self.instance(id),
            Dispatcher(id) => self.helper(solve::HelperId::Dispatcher(id)),
            Boxed => self.helper(solve::HelperId::Boxed),
        }
    }
}

#[derive(Default)]
pub(crate) struct InstancePlans<'s> {
    pub(crate) generated_calls: types::IdxVec<types::InstanceId, solve::GeneratedCalls>,
    pub(crate) init_calls: std::collections::BTreeMap<solve::Runtime, types::InstanceId>,
    pub(crate) boxed: Vec<(types::BoxedId, solve::DispatchArm)>,
    pub(crate) builtin_value_reads: BitSet,
    pub(crate) dispatch_arms: solve::DispatchArms,
    decisions: plans::Decisions<'s>,
    pub(crate) targets: CallTargets<FuncId>,
    pub(crate) locals: crate::hir_compat::Locals<'s>,
    pub(crate) capture_conversions: types::Pool<
        types::CaptureConversionSpan,
        (perry_hir::types::LocalId, solve::ValueCoercion),
    >,
    pub(crate) environment_fields: types::Pool<types::EnvFieldSpan, EnvironmentField>,
    pub(crate) environments: indexmap::IndexMap<types::FuncIdentity, Environment>,
}

pub(crate) struct Specialization<'s> {
    pub(crate) exception_displays: solve::ExceptionDisplays,
    pub(crate) templates: types::IdxVec<types::TemplateId, boundary::TemplateView<'s>>,
    function_templates: Vec<Option<types::TemplateId>>,
    writes: solve::WriteEffects,
    pub(crate) bodies: crate::source::InstanceBodies<'s>,
    pub(crate) sparse_arrays: bool,
    pub(crate) freezes_objects: bool,
    pub(crate) flags: solve::ProgramFlags,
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
    pub(crate) fn exception_displays(
        &self,
        owner: BodyOwner,
        site: Option<types::ExprIdx>,
    ) -> (&[solve::ExceptionDisplay], bool) {
        match site.and_then(|site| self.instances.decisions.site_at(owner, site).resolution) {
            Some(solve::SiteResolution::DisplayException { cases, symbol }) => {
                (&self.exception_displays[cases], symbol)
            }
            _ => (&[], true),
        }
    }

    /// Whether the initializer installs the `length` and `name` of the function objects, for
    /// code that reads them.
    pub(crate) fn installs_function_meta(&self) -> bool {
        !self.instances.boxed.is_empty()
            && (self.flags.reads_function_name || self.flags.reads_function_length)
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
        let flags = &self.flags;
        let holds = flags.reads_prototype || flags.uses_global_this || members.peek().is_some();
        holds && (flags.observes_integrity || members.any(|builtin| builtin.writes_receiver()))
    }

    /// Whether the initializer installs built-in objects: built-in members, the prototypes,
    /// `Symbol.toStringTag` values, or the getter and setter of an error's `stack`.
    pub(crate) fn initializes_builtins(&self) -> bool {
        self.builtin_arms().next().is_some()
            || !self.present_builtins.is_empty()
            || self.flags.uses_global_this
            || self.flags.error_views
            || self.flags.reads_prototype
            || self.flags.reads_to_string_tag
            || self
                .instances
                .init_calls
                .contains_key(&solve::Runtime::StackAccessors)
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

    pub(crate) fn loop_written(
        &self,
        owner: BodyOwner,
        body: &[perry_hir::ir::Stmt],
        test: Option<&perry_hir::ir::Expr>,
        write: impl FnMut(perry_hir::types::LocalId),
    ) {
        if let Some(inst) = self.instances.decisions.instance(owner) {
            self.writes
                .loop_locals(self.instances.expressions(), inst, body, test)
                .for_each(write);
        }
    }

    /// Calls `write` with each local that the calls `owner` makes at `site` may assign.
    pub(crate) fn call_written(
        &self,
        owner: BodyOwner,
        site: types::ExprIdx,
        write: impl FnMut(perry_hir::types::LocalId),
    ) {
        if let Some(inst) = self.instances.decisions.instance(owner) {
            self.writes.call_locals(inst, site).for_each(write);
        }
    }

    pub(crate) fn closure_value(&self, owner: BodyOwner, id: FuncId) -> Option<ClosureValue> {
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
    types.bind_imports(&decls);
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
        (&index, location_types),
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
    instances.generated_calls = solved.generated_calls;
    instances.init_calls = solved.init_calls;
    instances.boxed = solved
        .boxed
        .iter_enumerated()
        .filter(|(_, arm)| solved.live_instances.contains(arm.target.index()))
        .map(|(id, &arm)| (id, arm))
        .collect();
    instances.dispatch_arms = solved.dispatch_arms;
    let capture_free = index.capture_free_templates;
    let specialization = Specialization {
        exception_displays: solved.exception_displays,
        resources: solved.resources,
        freezes_objects: solved.instances.iter_enumerated().any(|(id, inst)| {
            solved.live_instances.contains(id.index()) && index.views[inst.template].freezes_objects
        }),
        templates: index.views,
        function_templates: index.functions,
        writes: solved.writes,
        bodies,
        sparse_arrays: source.sparse_arrays || solved.sparse_writes,
        flags: solved.flags,
        present_builtins: solved.present_builtins,
        locations: solved.locations,
        dict_reads: solved.dict_reads,
        capture_free,

        instances,
    };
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

    pub(crate) fn runtime_target(
        &self,
        owner: BodyOwner,
        arm: Option<types::InstanceId>,
        site: Option<types::ExprIdx>,
        function: solve::Runtime,
    ) -> Option<solve::GeneratedCall> {
        let id = arm.or_else(|| self.decisions.instance(owner))?;
        let calls = &self.generated_calls[id];
        calls
            .get(&(site, function))
            .or_else(|| calls.get(&(None, function)))
            .copied()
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
            // No function is called, so each compiles on its own, `this` on any receiver.
            (
                "uncalled_this.ts",
                "function f(this: any): number { return this.x; } console.log(2);",
            ),
            (
                "nullish_record_fields.ts",
                "function pick<O>(o: O) { const { x } = o; return check(x); } function check<T>(v: T) { return v === undefined ? 1 : 's'; } function mutate<S>(s: S) { if (s.items) s.items.push(2); else s.items = [1]; } const n: number = pick({ x: undefined }); const state = { items: undefined }; mutate(state); const override = { payload: null }; const merged = { payload: { a: 1 }, ...override }; console.log(n, state.items.length, merged.payload);",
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
