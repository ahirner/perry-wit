//! Source declarations used by type inference and MIR lowering.

use perry_contract::types::{INTEGERS, Integer};
use perry_input::imports;
pub(crate) use perry_input::imports::Imported;
use perry_wit_diagnostics::Result;
use pliron::context::Context;
use rustc_hash::FxHashMap as HashMap;
pub(crate) type TypeName = pliron::uniqued_any::Uniqued<String>;

#[derive(Default)]
pub(crate) struct Symbol<'h> {
    interface: Option<&'h perry_hir::ir::Interface>,
    alias: Option<&'h perry_hir::ir::TypeAlias>,
    pub(crate) reflective: Option<crate::index::ClassInstId>,
    class: Option<&'h perry_hir::ir::Class>,
    pub(crate) instance: Option<crate::index::ClassInstId>,
    pub(crate) import: Option<Imported<'h>>,
    pub(crate) foreign: Option<&'h crate::wit::Foreign<'h>>,
    integer: Option<Integer>,
}

#[derive(Clone, Copy)]
pub(crate) enum Declaration<'h> {
    Interface(&'h perry_hir::ir::Interface),
    Alias(&'h perry_hir::ir::TypeAlias),
    Class(&'h perry_hir::ir::Class),
}

impl<'h> Declaration<'h> {
    pub(crate) fn parameters(self) -> &'h [perry_hir::types::TypeParam] {
        match self {
            Self::Interface(interface) => &interface.type_params,
            Self::Alias(alias) => &alias.type_params,
            Self::Class(class) => &class.type_params,
        }
    }
}

impl<'h> Symbol<'h> {
    pub(crate) fn class_id(&self) -> Option<crate::source::ClassId> {
        crate::source::ClassId::of(self.class?)
    }

    pub(crate) fn declaration(&self) -> Option<Declaration<'h>> {
        self.interface
            .map(Declaration::Interface)
            .or_else(|| self.class.map(Declaration::Class))
            .or_else(|| self.alias.map(Declaration::Alias))
    }
}

pub(crate) struct Declarations<'h> {
    symbols: HashMap<TypeName, Symbol<'h>>,
    pub(crate) world: &'h crate::wit::WorldTypes<'h>,
}

impl<'h> Declarations<'h> {
    pub(crate) fn direct(
        &self,
        ctx: &Context,
        expr: &perry_hir::ir::Expr,
    ) -> Option<(crate::wit::MemberId, crate::wit::ImportKind)> {
        crate::wit::MemberId::direct(
            self.world,
            expr,
            |name| match self.symbol(TypeName::new(ctx, name.into()))?.import? {
                Imported::Foreign(id) => Some(id),
                _ => None,
            },
            |name| self.resource(ctx, TypeName::new(ctx, name.into())),
        )
    }

    pub(crate) fn new(
        ctx: &Context,
        interfaces: &'h [perry_hir::ir::Interface],
        type_aliases: &'h [perry_hir::ir::TypeAlias],
        imports: &'h [perry_hir::ir::Import],
        classes: &'h [perry_hir::ir::Class],
        world: &'h crate::wit::WorldTypes<'h>,
        locations: &crate::hir_compat::Locations,
    ) -> Result<Self> {
        let foreign = world.foreign();
        let mut declarations = Self {
            symbols: HashMap::default(),
            world,
        };
        for interface in interfaces {
            declarations.entry(ctx, &interface.name).interface = Some(interface);
        }
        for alias in type_aliases {
            declarations.entry(ctx, &alias.name).alias = Some(alias);
        }
        for import in imports {
            let source = import.source.as_str();
            let annotate = |e: perry_wit_diagnostics::Diagnostic| {
                e.with_fallback_span(locations.import_span(source))
            };
            let module = imports::Module::classify(source).map_err(annotate)?;
            for specifier in &import.specifiers {
                use perry_hir::ir::ImportSpecifier::*;
                let (local, name) = match specifier {
                    Named { imported, local } => (local.as_str(), Some(imported.as_str())),
                    Default { local } | Namespace { local } => (local.as_str(), None),
                };
                let value = module.resolve(source, name).map_err(annotate)?;
                let symbol = declarations.entry(ctx, local);
                symbol.import = Some(value);
                let Some(imported) = name else { continue };
                if import.source == "perry:types"
                    && let Some(&(_, _, spec)) =
                        INTEGERS.iter().find(|(name, _, _)| *name == imported)
                {
                    symbol.integer = Some(spec);
                    continue;
                }
                let source = source.strip_prefix("wit:").unwrap_or(source);
                let binding = format!("{source}#{imported}");
                if let Some(function) = world.function(&binding) {
                    if matches!(value, Imported::Other) {
                        symbol.import = Some(Imported::Foreign(function));
                    }
                } else if let Some(entry) = foreign.get(&binding) {
                    symbol.foreign = Some(entry);
                }
            }
        }
        for class in classes {
            if !crate::hir_compat::is_object_literal(&class.name) {
                declarations.entry(ctx, &class.name).class = Some(class);
            }
        }
        Ok(declarations)
    }

    pub(crate) fn bind_class(
        &mut self,
        ctx: &Context,
        name: &str,
        declaration: &'h perry_hir::ir::Class,
        id: crate::index::ClassInstId,
    ) {
        let symbol = self.entry(ctx, name);
        symbol.class = Some(declaration);
        symbol.instance = Some(id);
    }

    pub(crate) fn bind_reflection(
        &mut self,
        ctx: &Context,
        name: &str,
        id: crate::index::ClassInstId,
    ) {
        self.entry(ctx, name).reflective.get_or_insert(id);
    }

    fn entry(&mut self, ctx: &Context, name: &str) -> &mut Symbol<'h> {
        self.symbols
            .entry(TypeName::new(ctx, name.into()))
            .or_default()
    }

    pub(crate) fn declaration(&self, id: TypeName) -> Option<Declaration<'h>> {
        self.symbol(id)?.declaration()
    }

    pub(crate) fn symbol(&self, id: TypeName) -> Option<&Symbol<'h>> {
        self.symbols.get(&id)
    }

    pub(crate) fn integer_spec(&self, ctx: &Context, id: TypeName) -> Option<Integer> {
        if let Some(domain) = self.symbol(id).and_then(|s| s.integer) {
            return Some(domain);
        }
        match self.foreign_entry(ctx, id)? {
            crate::wit::Foreign::Type(value) | crate::wit::Foreign::Input(value) => value.integer(),
        }
    }

    pub(crate) fn foreign_entry(
        &self,
        ctx: &Context,
        id: TypeName,
    ) -> Option<&crate::wit::Foreign<'h>> {
        self.symbol(id).and_then(|s| s.foreign).or_else(|| {
            let name = id.get(ctx);
            self.world
                .foreign()
                .get(name.as_str())
                .filter(|_| perry_mir::ValueKind::builtin(name).is_none())
        })
    }

    pub(crate) fn foreign_type(
        &self,
        ctx: &Context,
        id: TypeName,
    ) -> Option<crate::wit::WitValue<'h>> {
        match self.foreign_entry(ctx, id)? {
            crate::wit::Foreign::Type(value) if self.declaration(id).is_none() => Some(*value),
            _ => None,
        }
    }

    pub(crate) fn resource(&self, ctx: &Context, name: TypeName) -> Option<u32> {
        let value = self.foreign_type(ctx, name)?;
        let resource = value.resource()?;
        if self.symbol(name).is_none_or(|s| s.foreign.is_none()) {
            let wit_parser::Type::Id(id) = value.ty else {
                return None;
            };
            if perry_contract::names::NamedType::get(value.resolve, id)?.qualified()
                != *name.get(ctx)
            {
                return None;
            }
        }
        Some(resource.key())
    }
}
