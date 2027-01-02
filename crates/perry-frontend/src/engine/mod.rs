//! Data-oriented monomorphization and type-inference engine over dense indices.
use self::types::Idx;
pub(crate) type BitSet = types::Bitmap;
pub(crate) mod boundary;
pub(crate) mod builtins;
pub(crate) mod decisions;
mod function_ids;
mod instances;
pub(crate) mod iteration;
mod plans;
pub(crate) mod program;
mod solve;
pub(crate) use solve::Observation;
pub(crate) mod statics;
pub(crate) mod types;

use crate::source::SourceModule;
use boundary::ModuleIndex;
use perry_hir::{
    ir::Expr,
    types::{FuncId, LocalId},
};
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
    ErasedFunction {
        identity: types::FuncIdentity,
        passed: Option<FuncId>,
    },
    Value(types::Ty),
    Boxed {
        ty: types::Ty,
        local: LocalId,
    },
}

#[derive(Clone, Copy)]
pub(crate) enum InstanceResult {
    Value(types::Ty),
    ErasedFunction(types::FuncIdentity),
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
    Settle(decisions::Settler),
    BoxedDispatcher,
    GeneratorResume,
    Dispatcher(decisions::Dispatcher),
    Timer(TimerSchedule, decisions::CallTarget),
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
        local: LocalId,
        ty: types::Ty,
        cell: bool,
    },
    Receiver(types::Ty),
    ClassEnvironment(types::ClassId),
    Settler(types::Ty),
    /// The own properties of a generator function expression's evaluation, which its function
    /// object and its generator objects share.
    GeneratorProperties(types::GeneratorKind),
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

pub(crate) struct Environment {
    pub(crate) record: pliron::r#type::TypedHandle<perry_mir::RecordType>,
    pub(crate) fields: types::EnvFieldSpan,
    pub(crate) functions: CapturedFunctions,
}

/// The captured variables without a field because each can only hold one capture-free function.
pub(crate) type CapturedFunctions = Vec<(LocalId, types::FuncIdentity)>;

#[derive(Default)]
pub(crate) struct CallTargets<T> {
    instances: types::IdxVec<types::InstanceId, Option<T>>,
    helpers: std::collections::BTreeMap<decisions::HelperId, T>,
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
        self.instances
            .get(id)
            .copied()
            .flatten()
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing emitted instance {id:?}"))
    }

    pub(crate) fn has_boxed_dispatcher(&self) -> bool {
        self.helpers.contains_key(&decisions::HelperId::Boxed)
    }

    pub(crate) fn generator_resume(&self) -> Option<T> {
        self.helpers.get(&decisions::HelperId::Resume).copied()
    }

    pub(crate) fn helper(&self, id: decisions::HelperId) -> Result<T> {
        self.helpers
            .get(&id)
            .copied()
            .ok_or_else(|| perry_wit_diagnostics::internal!("missing emitted helper {id:?}"))
    }

    pub(crate) fn callee(&self, target: decisions::FunctionTarget) -> Result<T> {
        use decisions::FunctionTarget::*;
        match target {
            Direct(id) | Closure(id) => self.instance(id),
            Dispatcher(id) => self.helper(decisions::HelperId::Dispatcher(id)),
            Boxed => self.helper(decisions::HelperId::Boxed),
        }
    }
}

pub(crate) struct InstancePlans<'s> {
    pub(crate) generated_calls: decisions::GeneratedCalls,
    pub(crate) boxed: indexmap::IndexMap<types::BoxedId, decisions::DispatchArm>,
    pub(crate) builtin_value_reads: BitSet,
    pub(crate) dispatch_arms: decisions::DispatchArms,
    decisions: plans::Decisions,
    expressions: boundary::Expressions<'s>,
    present_receivers: BitSet,
    variables: plans::Variables,
    pub(crate) targets: CallTargets<FuncId>,
    pub(crate) locals: crate::engine::iteration::Locals<'s>,
    pub(crate) environment_fields: types::Pool<types::EnvFieldSpan, EnvironmentField>,
    pub(crate) environments: indexmap::IndexMap<types::FuncIdentity, Environment>,
}

pub(crate) struct InstalledBuiltin {
    pub(crate) builtin: &'static perry_input::builtin::Builtin,
    pub(crate) arm: Option<types::BoxedId>,
}

pub(crate) struct Specialization<'s> {
    pub(crate) exception_displays: decisions::ExceptionDisplays,
    pub(crate) templates: types::IdxVec<types::TemplateId, boundary::TemplateView<'s>>,
    pub(crate) bodies: crate::engine::program::InstanceBodies<'s>,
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
    ) -> (&[decisions::ExceptionDisplay], bool) {
        match site.and_then(|site| {
            self.instances
                .decisions
                .site_at(&self.instances.expressions, owner, site)?
                .resolution
        }) {
            Some(decisions::SiteResolution::DisplayException { cases, symbol }) => {
                (&self.exception_displays[cases], symbol)
            }
            _ => (&[], true),
        }
    }

    /// Whether the initializer installs the `length` and `name` of the function objects, for
    /// code that reads them.
    pub(crate) fn installs_function_meta(&self) -> bool {
        (!self.instances.boxed.is_empty() || self.flags.observes(Observation::Prototype))
            && (self.flags.observes(Observation::FunctionName)
                || self.flags.observes(Observation::FunctionLength))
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
        let holds = flags.observes(Observation::Prototype)
            || flags.observes(Observation::GlobalThis)
            || members.peek().is_some();
        holds
            && (flags.observes_integrity()
                || members.any(|member| member.builtin.writes_receiver()))
    }

    /// Whether the initializer installs built-in objects: built-in members, the prototypes,
    /// `Symbol.toStringTag` values, or the getter and setter of an error's `stack`.
    pub(crate) fn initializes_builtins(&self) -> bool {
        !self.builtins.is_empty()
            || self.installs_function_meta()
            || self.flags.observes(Observation::GlobalThis)
            || self.flags.error_views()
            || self.flags.observes(Observation::Prototype)
            || self.flags.installs_to_string_tags()
            || self
                .instances
                .generated_calls
                .shared
                .contains_key(&perry_input::services::Runtime::StackAccessors)
    }
}

pub(crate) struct Planned<'h, 'r> {
    pub(crate) declarations: &'h crate::source::ModuleDeclarations,
    pub(crate) decls: crate::shapes::Declarations<'h>,
    pub(crate) locations: &'h crate::hir_compat::Locations<'h>,
    pub(crate) specialization: Specialization<'h>,
    pub(crate) exports: crate::hir_compat::Witnesses<'r, FuncId>,
    pub(crate) types: TypeTable,
    pub(crate) records: perry_mir::RecordLayouts,
}

pub(crate) fn specialize<'h, 'r: 'h>(
    ctx: &Context,
    source: &'h mut SourceModule<'_>,
    exports: Vec<crate::hir_compat::SourceWitness<'r>>,
    world: &'h crate::wit::WorldTypes<'h>,
) -> Result<Planned<'h, 'r>> {
    let mut types = TypeTable::new();
    let (index, decls) = ModuleIndex::build(
        ctx,
        &source.bodies,
        &source.declarations,
        &source.locations,
        world,
        &mut types,
    )?;
    let resources = std::mem::take(&mut source.resources);
    let inference = solve::solve(
        ctx,
        source,
        (exports, resources),
        &index,
        &decls,
        &mut types,
    )?;
    let mut records = perry_mir::RecordLayouts::default();
    let (specialization, exports) = instances::build(
        &source.bodies,
        &mut source.locations,
        index,
        &types,
        inference,
        (ctx, &mut records),
    )?;
    Ok(Planned {
        declarations: &source.declarations,
        decls,
        locations: &source.locations,
        specialization,
        exports,
        types,
        records,
    })
}

impl<'s> InstancePlans<'s> {
    pub(crate) fn boxed_arm(&self, id: types::BoxedId) -> Result<(u64, &decisions::DispatchArm)> {
        self.boxed
            .get_full(&id)
            .map(|(index, _, arm)| (perry_mir::function::arm(index), arm))
            .ok_or_else(|| perry_wit_diagnostics::internal!("unreachable function object"))
    }

    pub(crate) fn declares_present_receiver(&self, expr: &Expr) -> bool {
        crate::hir_compat::member(expr)
            .and_then(|(object, _)| self.expressions.index(object))
            .is_some_and(|site| self.present_receivers.contains(site.index()))
    }

    pub(crate) fn expressions(&self) -> &boundary::Expressions<'s> {
        &self.expressions
    }

    pub(crate) fn storage(&self, owner: BodyOwner, id: LocalId) -> Option<Storage> {
        let local = self.locals.index(id)?;
        self.variables
            .storage(self.decisions.instance(owner), (local, self.locals[local]))
    }

    pub(crate) fn reference(&self, owner: BodyOwner, expr: &Expr) -> Option<FuncId> {
        match *expr {
            Expr::LocalGet(id) => match self.storage(owner, id) {
                Some(Storage::ErasedFunction { passed, .. }) => passed,
                _ => None,
            },
            Expr::FuncRef(id) => Some(id),
            _ => None,
        }
    }

    /// The module variables that can only hold one function without run-time data.
    pub(crate) fn erased_variables(
        &self,
        initializer: types::TemplateId,
    ) -> impl Iterator<Item = (LocalId, types::FuncIdentity)> {
        let variables = (self.locals.iter()).filter(move |l| l.address.owner == initializer);
        variables.filter_map(
            |local| match self.storage(BodyOwner::Initializer, local.id)? {
                Storage::ErasedFunction { identity, .. } => Some((local.id, identity)),
                _ => None,
            },
        )
    }

    pub(crate) fn static_fields(&self) -> impl Iterator<Item = LocalId> {
        self.locals
            .iter()
            .filter(|local| local.flags.contains(types::LocalFlags::STATIC_FIELD))
            .map(|local| local.id)
    }

    pub(crate) fn local(&self, id: LocalId) -> Result<&types::LocalInfo<'_>> {
        self.locals
            .row(id)
            .ok_or_else(|| perry_wit_diagnostics::internal!("unindexed local {id}"))
    }

    pub(crate) fn selected(&self, owner: BodyOwner, expr: &Expr) -> Option<usize> {
        let expressions = &self.expressions;
        let control = expressions.controls.get(&expressions.index(expr)?)?;
        match self
            .decisions
            .site_at(&self.expressions, owner, *control)?
            .resolution
        {
            Some(decisions::SiteResolution::Selected(arm)) => Some(arm),
            _ => None,
        }
    }

    pub(crate) fn runtime_target(
        &self,
        owner: BodyOwner,
        arm: Option<types::InstanceId>,
        site: Option<types::ExprIdx>,
        function: perry_input::services::Runtime,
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

    pub(crate) fn site(&self, owner: BodyOwner, expr: &Expr) -> Result<decisions::SiteEntry> {
        self.decisions
            .site(&self.expressions, owner, expr)
            .ok_or_else(|| perry_wit_diagnostics::internal!("unindexed HIR expression {expr:?}"))
    }
}

#[cfg(test)]
mod tests {
    use super::types::{Access, Layout, TemplateId, Ty, TypeTable, placed};
    use crate::Absence;
    use pliron::context::Context;
    use std::collections::BTreeMap;

    #[test]
    fn an_unwritten_reference_can_be_absent_and_a_dynamic_write_can_replace_it() {
        let mut table = TypeTable::new();
        let list = table.allocate(Layout::Array(Ty::NUMBER), Ty::OPEN);
        assert_eq!(table.unwritten(list), table.union(&[list, Ty::VOID]));
        assert_eq!(placed(&mut table, list, Ty::DYNAMIC), Ty::DYNAMIC);
        assert_eq!(placed(&mut table, Ty::NUMBER, Ty::DYNAMIC), Ty::NUMBER);
    }

    #[test]
    fn a_list_that_holds_itself_keeps_one_layout() {
        let mut table = TypeTable::new();
        let lists = [(); 2].map(|()| table.allocate(Layout::Array(Ty::BOTTOM), Ty::OPEN));
        for list in lists {
            table.store(list, Layout::Array(list));
        }
        let joined = table.join(lists[0], lists[1]);
        assert_eq!(lists.map(|list| table.canonical(list)), [joined; 2]);
        assert_eq!(table.element_slot(joined), Some(joined));
    }

    #[test]
    fn a_union_follows_the_layouts_of_its_objects() {
        let mut table = TypeTable::new();
        let ctx = Context::new();
        let tags = ["one", "two"].map(|tag| table.literal(&ctx, tag));
        let [one, two, wide] = [tags[0], tags[1], Ty::STRING].map(|tag| {
            let field = table.property("kind", tag);
            let record = table.object(&[field], None);
            table.layout(record).expect("a record layout")
        });
        let [one, two] = [one, two].map(|layout| table.allocate(layout, Ty::OPEN));
        let union = table.union(&[one, two]);
        assert_eq!(table.alternatives(union), [one, two]);
        table.take_accesses();
        table.alternatives(union);
        table.store(one, wide);
        let object = table.canonical(union);
        assert_eq!([one, two].map(|ty| table.canonical(ty)), [object; 2]);
        assert_eq!(table.layout(object), Some(wide));
        let accesses = table.take_accesses();
        assert_eq!(accesses[0], Access::Read(union));
        assert!(accesses.contains(&Access::Changed(union)));
    }

    #[test]
    fn type_table_canonical_unions_and_joins() {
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

        let a = table.property("a", Ty::NUMBER);
        let b = table.property("b", Ty::STRING);
        let o1 = table.object(&[b, a], None);
        let o2 = table.object(&[a, b], None);
        assert_ne!(o1, o2);

        let record = table.allocate(table.layout(o1), Ty::OPEN);
        let nullable = table.union(&[Ty::NULL, record]);
        let pending = table.allocate(Layout::Promise(Ty::NULL, Ty::NUMBER), Ty::OPEN);
        let resolved = table.allocate(Layout::Promise(nullable, Ty::STRING), Ty::OPEN);
        let joined = table.join(pending, resolved);
        assert_eq!(table.join(resolved, pending), joined);
        assert_eq!(table.canonical(pending), table.canonical(resolved));
        assert_eq!(table.layout(joined), Some(Layout::Promise(nullable, u1)));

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
                !pliron_control::functions(pliron::op::Op::get_operation(&module), &ctx).is_empty(),
                "{name}: expected emitted functions or classes"
            );
        }
    }
}
