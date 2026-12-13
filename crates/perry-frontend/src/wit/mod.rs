//! Source types and ownership helpers for a resolved component contract.
mod types;
use indexmap::IndexMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct MemberId(usize);
pub(crate) use types::supported;

use perry_contract::types::Integer;
use perry_contract::{
    names::{canonical_type, to_camel_case},
    types::Input,
};
use perry_hir::ir::Expr;
use std::collections::HashMap;
use wit_parser::{FunctionKind, Handle, Resolve, Type, TypeDefKind, TypeId, WorldId};

#[derive(Clone, Copy)]
pub(crate) struct WitValue<'r> {
    pub(crate) resolve: &'r Resolve,
    pub(crate) ty: Type,
}

// WIT indices are scoped to a resolver. A world and the HTTP adapter may both own type 0.
impl PartialEq for WitValue<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.resolve, other.resolve) && self.ty == other.ty
    }
}
impl Eq for WitValue<'_> {}
impl std::hash::Hash for WitValue<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::ptr::hash(self.resolve, state);
        self.ty.hash(state);
    }
}

impl<'r> WitValue<'r> {
    pub(crate) fn canonical_id(self) -> Option<TypeId> {
        let Type::Id(id) = self.ty else { return None };
        Some(canonical_type(self.resolve, id))
    }

    pub(crate) fn result(self) -> Option<WitResult<'r>> {
        let result = perry_contract::result_type(self.resolve, self.ty)?;
        let payload = |ty| Self { ty, ..self };
        Some(WitResult {
            ok: result.ok.map(payload),
            err: result.err.map(payload),
        })
    }

    pub(crate) fn canonical(self) -> Self {
        let Some(id) = self.canonical_id() else {
            return self;
        };
        let ty = match self.resolve.types[id].kind {
            TypeDefKind::Type(ty) => ty,
            _ => Type::Id(id),
        };
        Self { ty, ..self }
    }

    pub(crate) fn integer(self) -> Option<Integer> {
        let ty = self.canonical().ty;
        perry_contract::types::INTEGERS
            .iter()
            .find(|(_, wit, _)| *wit == ty)
            .map(|&(_, _, domain)| domain)
    }

    pub(crate) fn resource(self) -> Option<ResourceId> {
        let id = self.canonical_id()?;
        let owner = match self.resolve.types[id].kind {
            TypeDefKind::Resource => id,
            TypeDefKind::Handle(Handle::Own(owner) | Handle::Borrow(owner)) => {
                canonical_type(self.resolve, owner)
            }
            _ => return None,
        };
        Some(ResourceId::of(owner))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct ResourceId(u32);

impl ResourceId {
    pub(crate) fn of(id: TypeId) -> Self {
        Self(id.index() as u32)
    }
    pub(crate) fn key(self) -> u32 {
        self.0
    }
}

impl std::borrow::Borrow<u32> for ResourceId {
    fn borrow(&self) -> &u32 {
        &self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ImportKind {
    Function,
    Static,
    Method,
}

#[derive(Clone, Copy)]
pub(crate) struct WitResult<'r> {
    pub(crate) ok: Option<WitValue<'r>>,
    pub(crate) err: Option<WitValue<'r>>,
}

pub(crate) enum ImportResult<'r> {
    Value(Option<WitValue<'r>>),
    Async(Option<WitValue<'r>>),
    Throws(WitResult<'r>),
}

pub(crate) struct ImportSignature<'r> {
    pub(crate) abi_params: Option<Vec<WitValue<'r>>>,
    pub(crate) result: Option<WitValue<'r>>,
    is_async: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Foreign<'r> {
    Type(WitValue<'r>),
    Input(WitValue<'r>),
}

#[derive(Default)]
pub struct WorldTypes<'r> {
    foreign: HashMap<String, Foreign<'r>>,
    imports: IndexMap<String, ImportSignature<'r>>,
    constructors: MemberGroup,
    statics: HashMap<String, MemberGroup>,
    methods: IndexMap<String, MemberGroup>,
    pub(crate) drops: HashMap<u32, MemberId>,
}

impl<'r> WorldTypes<'r> {
    pub fn new(resolve: &'r Resolve, world: Option<WorldId>) -> Self {
        Self::with_imports(resolve, world, |_, _, _| None::<()>).0
    }

    /// Register the functions accepted by the component ABI alongside their source declarations.
    pub fn with_imports<I>(
        resolve: &'r Resolve,
        world: Option<WorldId>,
        mut bind: impl FnMut(&str, &str, &wit_parser::Function) -> Option<I>,
    ) -> (Self, Vec<I>) {
        let mut bindings = Vec::new();
        let mut types = Self {
            foreign: types::foreign(resolve, world),
            ..Default::default()
        };
        let Some(world) = world else {
            return (types, bindings);
        };
        let imports = &resolve.worlds[world].imports;
        for entry in perry_contract::world_functions(resolve, imports.iter()) {
            let f = entry.function;
            let module = entry
                .interface
                .map_or_else(|| "$root".into(), |_| resolve.name_world_key(entry.key));
            let binding = format!("{module}#{}", to_camel_case(&f.name));
            let import = bind(&module, &binding, f);
            let name = || to_camel_case(f.item_name());
            let group = match f.kind {
                FunctionKind::Method(id) => Some((id, types.methods.entry(name()).or_default())),
                FunctionKind::Static(id)
                | FunctionKind::AsyncStatic(id)
                | FunctionKind::StaticGetter(id)
                | FunctionKind::StaticSetter(id) => {
                    Some((id, types.statics.entry(name()).or_default()))
                }
                FunctionKind::Constructor(id) => Some((id, &mut types.constructors)),
                _ => None,
            }
            .and_then(|(owner, members)| {
                let member = members
                    .entry(canonical_type(resolve, owner).index() as u32)
                    .or_default();
                (!f.kind.is_async()
                    && f.kind.accessor().is_none()
                    && f.params
                        .iter()
                        .all(|p| types::supported(resolve, Input::Reference(p.ty))))
                .then_some(member)
            });
            if import.is_some() || group.is_some() {
                let function = ImportSignature::new(
                    resolve,
                    import.as_ref().map(|_| f.params.iter().map(|p| p.ty)),
                    f.result,
                    f.kind.is_async(),
                );
                if import.is_some() {
                    types.foreign.remove(&binding);
                }
                let entry = types.imports.entry(binding);
                let id = MemberId(entry.index());
                if import.is_some() {
                    entry.insert_entry(function);
                } else {
                    entry.or_insert(function);
                }
                if let Some(member) = group {
                    member.get_or_insert(id);
                }
            }
            bindings.extend(import);
        }
        for (key, id) in perry_contract::world_interfaces(imports) {
            let module = resolve.name_world_key(key);
            for (name, id) in perry_contract::interface_resources(resolve, id) {
                let drop = perry_contract::ResourceOperation::Drop.name(name);
                let binding = format!("{module}#{drop}");
                let entry = types.imports.entry(binding);
                let member = MemberId(entry.index());
                entry.or_insert(ImportSignature {
                    abi_params: None,
                    result: None,
                    is_async: false,
                });
                types.drops.entry(id.index() as u32).or_insert(member);
            }
        }
        (types, bindings)
    }

    pub(crate) fn absent_static(&self, resource: u32, key: &str) -> bool {
        if matches!(
            key,
            "name"
                | "length"
                | "prototype"
                | "constructor"
                | "arguments"
                | "caller"
                | "apply"
                | "bind"
                | "call"
                | "toString"
                | "valueOf"
                | "toLocaleString"
                | "isPrototypeOf"
                | "hasOwnProperty"
                | "propertyIsEnumerable"
                | "__proto__"
                | "__defineGetter__"
                | "__defineSetter__"
                | "__lookupGetter__"
                | "__lookupSetter__"
        ) {
            return false;
        }
        self.drops.contains_key(&resource)
            && !self
                .statics
                .get(key)
                .is_some_and(|members| members.contains_key(&resource))
    }

    pub(crate) fn foreign(&self) -> &HashMap<String, Foreign<'r>> {
        &self.foreign
    }

    /// Expose additional named WIT types from another world (used by `perry:http-handler`
    /// adapters so user modules keep their SDK record types alongside `wasi:http/types`).
    pub fn merge_types_from(&mut self, resolve: &'r Resolve, world: WorldId) {
        self.foreign
            .retain(|name, _| !name.starts_with("perry:wit-types#"));
        for (name, entry) in types::foreign(resolve, Some(world)) {
            if !name.contains('#') {
                self.foreign.insert(name, entry);
            } else {
                self.foreign.entry(name).or_insert(entry);
            }
        }
    }

    pub(crate) fn function(&self, name: &str) -> Option<MemberId> {
        let (index, _, signature) = self.imports.get_full(name)?;
        signature.abi_params.as_ref().map(|_| MemberId(index))
    }

    pub(crate) fn signatures(&self) -> impl Iterator<Item = &ImportSignature<'r>> {
        self.imports.values()
    }
    pub fn import_function(
        &mut self,
        resolve: &'r Resolve,
        module: &str,
        name: &str,
        params: impl IntoIterator<Item = Type>,
        result: Option<Type>,
        is_async: bool,
    ) -> String {
        let binding = format!("{module}#{name}");
        let function = ImportSignature::new(resolve, Some(params), result, is_async);
        self.foreign.remove(&binding);
        self.imports.insert(binding.clone(), function);
        binding
    }
}

impl<'r> ImportSignature<'r> {
    pub(crate) fn outcome(&self, kind: ImportKind) -> ImportResult<'r> {
        if self.is_async {
            ImportResult::Async(self.result)
        } else if kind != ImportKind::Function
            && let Some(result) = self.result.and_then(WitValue::result)
        {
            ImportResult::Throws(result)
        } else {
            ImportResult::Value(self.result)
        }
    }

    fn new(
        resolve: &'r Resolve,
        params: Option<impl IntoIterator<Item = Type>>,
        result: Option<Type>,
        is_async: bool,
    ) -> Self {
        let value = |ty| WitValue { resolve, ty };
        Self {
            abi_params: params.map(|params| params.into_iter().map(value).collect()),
            result: result.map(value),
            is_async,
        }
    }
}

impl MemberId {
    pub(crate) fn signature<'a, 'r>(self, world: &'a WorldTypes<'r>) -> &'a ImportSignature<'r> {
        &world.imports[self.0]
    }

    pub(crate) fn binding<'a, 'r>(
        self,
        world: &'a WorldTypes<'r>,
    ) -> perry_wit_diagnostics::Result<(&'a str, &'a ImportSignature<'r>)> {
        world
            .imports
            .get_index(self.0)
            .map(|(name, signature)| (name.as_str(), signature))
            .ok_or_else(|| perry_wit_diagnostics::internal!("unknown WIT import"))
    }
}

/// A declared member can lack a callable import binding.
type MemberGroup = HashMap<u32, Option<MemberId>>;

#[derive(Clone, Copy)]
pub(crate) enum MemberGroupId {
    Method(usize),
    Drop,
}

impl MemberGroupId {
    pub(crate) fn member(self, world: &WorldTypes, owner: u32) -> Option<MemberId> {
        match self {
            Self::Method(id) => *world.methods.get_index(id)?.1.get(&owner)?,
            Self::Drop => world.drops.get(&owner).copied(),
        }
    }
}

pub(crate) enum BoundMember<'h> {
    Known(MemberId, ImportKind),
    Receiver(&'h Expr, MemberGroupId),
}

impl<'h> BoundMember<'h> {
    pub(crate) fn at(
        ctx: &pliron::context::Context,
        expr: &'h Expr,
        decls: &crate::shapes::Declarations,
        is_dispose_key: impl FnOnce(&Expr) -> bool,
    ) -> Option<Self> {
        use crate::hir_compat::{MemberKey, class_receiver, member};
        let world = decls.world;
        if world.imports.is_empty() {
            return None;
        }
        let (class, group) = match expr {
            Expr::New { class_name, .. } => (class_name.as_str(), &world.constructors),
            Expr::StaticMethodCall {
                class_name,
                method_name,
                ..
            } => (class_name.as_str(), world.statics.get(method_name)?),
            Expr::Call { callee, .. } => {
                if let Expr::ExternFuncRef { name, .. } = callee.as_ref() {
                    let symbol = crate::shapes::TypeName::new(ctx, name.clone());
                    let id = match decls.symbol(symbol).and_then(|s| s.import) {
                        Some(crate::shapes::Imported::Foreign(id)) => id,
                        _ => world.function(name)?,
                    };
                    return Some(Self::Known(id, ImportKind::Function));
                }
                let (object, property) = member(callee)?;
                match property {
                    MemberKey::Named(name, _) => {
                        if let Some(class) = class_receiver(object) {
                            (class, world.statics.get(name)?)
                        } else {
                            return Some(Self::Receiver(
                                object,
                                MemberGroupId::Method(world.methods.get_index_of(name)?),
                            ));
                        }
                    }
                    MemberKey::Computed(key, _)
                        if !world.drops.is_empty() && is_dispose_key(key) =>
                    {
                        return Some(Self::Receiver(object, MemberGroupId::Drop));
                    }
                    MemberKey::Computed(..) => return None,
                }
            }
            _ => return None,
        };
        group
            .get(&decls.resource(ctx, crate::shapes::TypeName::new(ctx, class.into()))?)
            .copied()
            .flatten()
            .map(|id| Self::Known(id, ImportKind::Static))
    }
}

pub(crate) fn owned_resource(resolve: &Resolve, ty: Type) -> Option<TypeId> {
    let Type::Id(id) = ty else { return None };
    let id = canonical_type(resolve, id);
    match resolve.types[id].kind {
        TypeDefKind::Handle(Handle::Own(owner)) => Some(canonical_type(resolve, owner)),
        TypeDefKind::Resource => Some(id),
        _ => None,
    }
}
