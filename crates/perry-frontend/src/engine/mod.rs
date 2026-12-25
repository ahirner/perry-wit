//! Data-oriented monomorphization and type-inference engine over dense indices.
use self::types::Idx;
pub(crate) type BitSet = types::Bitmap;
pub(crate) mod boundary;
pub(crate) mod builtins;
mod function_ids;
mod instances;
mod plans;
pub(crate) mod solve;
pub(crate) mod types;

use crate::source::SourceModule;
use boundary::ModuleIndex;
use perry_hir::types::{FuncId, LocalId};
use perry_wit_diagnostics::Result;
pub(crate) use plans::BodyOwner;
use pliron::context::Context;
use types::TypeTable;

impl function_ids::FunctionIds {
    fn assign(&mut self, original: Option<FuncId>) -> Result<FuncId> {
        self.next(original)
            .ok_or_else(|| perry_wit_diagnostics::internal!("function identifier limit"))
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Storage {
    UnusedArgument,
    ErasedFunction(Option<FuncId>),
    Value(types::Ty),
    Boxed { ty: types::Ty, local: LocalId },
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
    /// An export adapter: converts resource handles and the WIT result around a call.
    Export {
        target: crate::hir_compat::Target<types::InstanceId>,
        wit_result: bool,
    },
    Settle(solve::Settler),
    BoxedDispatcher,
    GeneratorResume,
    Dispatcher(solve::Dispatcher),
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
        cell: bool,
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
            Self::Capture { local, ty, cell } => Storage::local(ty, cell.then_some(local)),
            Self::Receiver(ty) | Self::Settler(ty) => Storage::Value(ty),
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

    pub(crate) fn generator_resume(&self) -> Option<T> {
        self.helpers.get(&solve::HelperId::Resume).copied()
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
    pub(crate) generated_calls: solve::GeneratedCalls,
    pub(crate) boxed: indexmap::IndexMap<types::BoxedId, solve::DispatchArm>,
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

pub(crate) struct InstalledBuiltin {
    pub(crate) builtin: &'static boundary::Builtin,
    pub(crate) arm: Option<types::BoxedId>,
}

pub(crate) struct Specialization<'s> {
    pub(crate) exception_displays: solve::ExceptionDisplays,
    pub(crate) templates: types::IdxVec<types::TemplateId, boundary::TemplateView<'s>>,
    function_templates: Vec<Option<types::TemplateId>>,
    pub(crate) bodies: crate::source::InstanceBodies<'s>,
    pub(crate) freezes_objects: bool,
    pub(crate) flags: solve::ProgramFlags,
    pub(crate) builtins: Vec<InstalledBuiltin>,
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
        match site.and_then(|site| self.instances.decisions.site_at(owner, site)?.resolution) {
            Some(solve::SiteResolution::DisplayException { cases, symbol }) => {
                (&self.exception_displays[cases], symbol)
            }
            _ => (&[], true),
        }
    }

    /// Whether the initializer installs the `length` and `name` of the function objects, for
    /// code that reads them.
    pub(crate) fn installs_function_meta(&self) -> bool {
        (!self.instances.boxed.is_empty() || self.flags.reads_prototype)
            && (self.flags.reads_function_name || self.flags.reads_function_length)
    }

    /// Whether the initializer freezes the built-in objects, as `node --frozen-intrinsics` does,
    /// which only code that holds one tells apart: it mutates, describes or tests the integrity
    /// of a dynamic value, or calls a built-in method that writes its receiver. Code holds a
    /// built-in object once it reads a prototype, `globalThis` or a built-in member's value.
    pub(crate) fn freezes_intrinsics(&self) -> bool {
        let mut members = self
            .builtins
            .iter()
            .filter(|member| member.arm.is_some())
            .peekable();
        let flags = &self.flags;
        let holds = flags.reads_prototype || flags.uses_global_this || members.peek().is_some();
        holds
            && (flags.observes_integrity()
                || members.any(|member| member.builtin.writes_receiver()))
    }

    /// Whether the initializer installs built-in objects: built-in members, the prototypes,
    /// `Symbol.toStringTag` values, or the getter and setter of an error's `stack`.
    pub(crate) fn initializes_builtins(&self) -> bool {
        !self.builtins.is_empty()
            || self.installs_function_meta()
            || self.flags.uses_global_this
            || self.flags.error_views()
            || self.flags.reads_prototype
            || self.flags.reads_to_string_tag
            || self
                .instances
                .generated_calls
                .shared
                .contains_key(&solve::Runtime::StackAccessors)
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
        self.instances
            .decisions
            .site_at(owner, index)?
            .environment()
    }
}

pub(crate) fn lower_module<'r>(
    ctx: &mut Context,
    mut source: SourceModule<'_>,
    exports: Vec<crate::hir_compat::SourceWitness<'r>>,
    world: &crate::wit::WorldTypes<'_>,
) -> Result<crate::LoweredProgram<'r>> {
    let mut types = TypeTable::new();
    let (mut index, decls) = ModuleIndex::build(
        ctx,
        &source.bodies,
        &source.declarations,
        &source.locations,
        world,
        &mut types,
    )?;
    let resources = std::mem::take(&mut source.resources);
    let (solved, exports) = solve::solve(
        ctx,
        &source,
        (exports, resources),
        &index,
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
        bodies,
        flags: solved.flags,
        builtins: solved.builtins,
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
    pub(crate) fn boxed_arm(&self, id: types::BoxedId) -> Result<(u64, &solve::DispatchArm)> {
        self.boxed
            .get_full(&id)
            .map(|(index, _, arm)| (perry_mir::function::arm(index), arm))
            .ok_or_else(|| perry_wit_diagnostics::internal!("unreachable function object"))
    }

    pub(crate) fn expressions(&self) -> &plans::Expressions<'s> {
        &self.decisions.expressions
    }

    pub(crate) fn storage(
        &self,
        owner: BodyOwner,
        id: perry_hir::types::LocalId,
    ) -> Option<Storage> {
        let local = self.locals.index(id)?;
        let owner = match self.locals.rows[local].storage {
            types::LocalStorage::Module(_) => BodyOwner::Initializer,
            types::LocalStorage::Activation(_) => owner,
        };
        self.decisions.storage(owner, local)
    }

    pub(crate) fn static_fields(&self) -> impl Iterator<Item = perry_hir::types::LocalId> {
        self.locals
            .rows
            .iter()
            .filter(|local| local.flags.contains(types::LocalFlags::STATIC_FIELD))
            .map(|local| local.id)
    }

    pub(crate) fn local(&self, id: perry_hir::types::LocalId) -> Result<&types::LocalInfo> {
        self.locals
            .row(id)
            .ok_or_else(|| perry_wit_diagnostics::internal!("unindexed local {id}"))
    }

    pub(crate) fn selected(&self, owner: BodyOwner, expr: &perry_hir::ir::Expr) -> Option<usize> {
        let expressions = &self.decisions.expressions;
        let control = expressions.controls.get(expressions.index(expr)?)?;
        match self.decisions.site_at(owner, *control)?.resolution {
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
    ) -> Option<types::InstanceId> {
        self.generated_calls
            .target(self.runtime_owner(owner, arm), site, function)
    }

    pub(crate) fn runtime_owner(
        &self,
        owner: BodyOwner,
        arm: Option<types::InstanceId>,
    ) -> Option<types::InstanceId> {
        arm.or_else(|| self.decisions.instance(owner))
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
    use super::types::{Access, TemplateId, Ty, TyKind, TypeTable};
    use crate::Absence;
    use perry_hir::types::Type as HirType;
    use pliron::context::Context;
    use std::collections::BTreeMap;

    #[test]
    fn a_list_that_holds_itself_keeps_one_layout() {
        let mut table = TypeTable::new();
        let lists = [(); 2].map(|()| table.allocate(TyKind::Array(Ty::BOTTOM), Ty::OPEN));
        for list in lists {
            table.store(list, TyKind::Array(list));
        }
        let joined = table.join(lists[0], lists[1]);
        assert_eq!(lists.map(|list| table.canonical(list)), [joined; 2]);
        assert_eq!(table.element_slot(joined), Some(joined));
    }

    #[test]
    fn a_union_follows_the_layouts_of_its_objects() {
        let mut table = TypeTable::new();
        let ctx = Context::new();
        let [one, two, wide] = [
            HirType::StringLiteral("one".into()),
            HirType::StringLiteral("two".into()),
            HirType::String,
        ]
        .map(|tag| {
            let tag = table.intern_hir(&ctx, &tag, true);
            let field = table.property("kind", tag, false);
            let record = table.object(&[field], None);
            table.form(record)
        });
        let [one, two] = [one, two].map(|layout| table.allocate(layout, Ty::OPEN));
        let union = table.union(&[one, two]);
        assert_eq!(table.alternatives(union), [one, two]);
        table.take_accesses();
        table.alternatives(union);
        table.store(one, wide);
        let object = table.canonical(union);
        assert_eq!([one, two].map(|ty| table.canonical(ty)), [object; 2]);
        assert_eq!(table.kind(object), wide);
        let accesses = table.take_accesses();
        assert_eq!(accesses[0], Access::Read(union));
        assert!(accesses.contains(&Access::Changed(union)));
    }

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

        let absent = table.union(&[Ty::NULL, Ty::VOID]);
        assert_eq!(
            table.strip_nullish(absent),
            (Ty::NEVER, Some(Absence::Both)),
            "lost an absent alternative"
        );

        let (defined, abs) = table.strip_nullish(u3);
        assert_eq!(defined, u1);
        assert_eq!(abs, Some(Absence::Undefined));

        let without_undef = table.exclude_absences(u3, Absence::Undefined);
        assert_eq!(without_undef, u1);

        let f1 = table.func(TemplateId::test_id(1).uncaptured());
        let f2 = table.func(TemplateId::test_id(2).uncaptured());
        assert_ne!(f1, f2);
        let nullable_fn = table.union(&[f1, Ty::NULL]);
        let mixed = table.union(&[f1, Ty::STRING]);
        assert!(table.is_function_set(nullable_fn));
        assert!(!table.is_function_set(absent));
        assert!(!table.is_function_set(mixed));

        let captures = Some((1, true));
        let pattern = table.regex(perry_mir::RegexShape {
            global: Some(true),
            captures,
        });
        let single = table.regex(perry_mir::RegexShape {
            global: Some(false),
            captures,
        });
        let common = table.regex(perry_mir::RegexShape {
            global: None,
            captures,
        });
        let optional = table.union(&[common, Ty::VOID]);
        assert_eq!(table.union(&[single, Ty::VOID, pattern]), optional);

        let a = table.property("a", Ty::NUMBER, false);
        let b = table.property("b", Ty::STRING, false);
        let o1 = table.object(&[b, a], None);
        let o2 = table.object(&[a, b], None);
        assert_ne!(o1, o2);

        let record = table.allocate(table.form(o1), Ty::OPEN);
        let nullable = table.union(&[Ty::NULL, record]);
        let pending = table.allocate(TyKind::Promise(Ty::NULL, Ty::NUMBER), Ty::OPEN);
        let resolved = table.allocate(TyKind::Promise(nullable, Ty::STRING), Ty::OPEN);
        let joined = table.join(pending, resolved);
        assert_eq!(table.join(resolved, pending), joined);
        assert_eq!(table.canonical(pending), table.canonical(resolved));
        assert_eq!(table.kind(joined), TyKind::Promise(nullable, u1));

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
