//! Map frontend declarations and record identities to MIR representations.
//!
//! Frontend record identities map to carriers; object construction evaluates fields in source order.
use crate::lower::{
    Diagnostic, LocalBinding, Result, bail_diag, codes, diag, ensure_diag, missing_type_annotation,
    unsupported,
};
use perry_mir::{
    ArrayType, OptionalType, PlironResultExt as _, PromiseType, RecordKind, RecordType, StringType,
};
use pliron::{
    builtin::types::{FP64Type, IntegerType, Signedness},
    context::Context,
    identifier::Identifier,
    r#type::{TypeHandle, TypedHandle},
};
use std::collections::HashMap;

mod collection_types;
use crate::engine::types::{LocId, LocalFlags, ObjectProp, PropertiesId, Ty, TyKind};
use crate::shapes::{Declarations, TypeName, generics::InstanceKey};

mod generics;
mod representation;
mod resolved;
mod unions;

/// The runtime carrier type of a binding, paired with its declared WIT integer domain when
/// annotated with a width-specific integer type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct BindingType {
    pub(super) carrier: TypeHandle,
    pub(super) integer: Option<TypedHandle<IntegerType>>,
}

impl BindingType {
    pub(super) const fn plain(carrier: TypeHandle) -> Self {
        Self {
            carrier,
            integer: None,
        }
    }

    fn integer(ctx: &Context, domain: TypedHandle<IntegerType>) -> Self {
        let carrier = if domain.deref(ctx).width() == 64 {
            perry_mir::BigIntType::get(ctx).into()
        } else {
            FP64Type::get(ctx).into()
        };
        Self {
            carrier,
            integer: Some(domain),
        }
    }

    pub(super) fn wit_type(self) -> TypeHandle {
        self.integer.map_or(self.carrier, Into::into)
    }

    pub(super) fn expected_type(self, ctx: &Context) -> TypeHandle {
        self.integer
            .filter(|int| int.deref(ctx).width() == 64)
            .map_or(self.carrier, Into::into)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ShapeKey {
    Application(InstanceKey),
    Structural(PropertiesId),
}

pub(super) struct Prepared<'h> {
    pub(super) source: &'h crate::engine::types::TypeTable,
    bindings: crate::engine::types::IdxVec<Ty, Result<BindingType>>,
}

pub(super) struct Preparing<'h> {
    source: &'h mut crate::engine::types::TypeTable,
    wit_input: bool,
    resolved: [Vec<Option<BindingType>>; 2],
    timer: Option<TypeHandle>,
    /// A record guards recursion through the aliases above it.
    applications: Vec<Option<InstanceKey>>,
    projections: HashMap<(ShapeKey, bool), Option<TypeHandle>>,
    union_records: HashMap<PropertiesId, PropertiesId>,
}

pub(super) struct Shapes<'h, T = Prepared<'h>> {
    pub(super) specialization: &'h crate::engine::Specialization<'h>,
    pub(super) records: perry_mir::RecordLayouts,
    pub(super) types: T,
    pub(super) module: pliron::builtin::ops::ModuleOp,
    pub(super) foreign_wrappers: HashMap<(&'h str, Vec<TypeHandle>), Identifier>,
    pub(super) promise_coercions: HashMap<(TypeHandle, TypeHandle), Identifier>,
    /// The module bindings shared through global slots in `LocalId` order, each with its layout
    /// once declared.
    globals: Vec<(perry_hir::types::LocalId, Option<LocalBinding<TypeHandle>>)>,
    pub(super) decls: &'h Declarations<'h>,
    callables: crate::engine::BitSet,
    pub(super) class_records: HashMap<TypeHandle, crate::shapes::ClassShape<'h>>,
    pub(super) locations: &'h crate::hir_compat::Locations<'h>,
    /// The binding table that each function leaves unbound for the next, which takes it
    /// instead of allocating a slot per module local.
    pub(super) bindings: Option<super::bindings::Bindings<'h, LocalBinding>>,
}

pub(super) fn identifier(name: &str) -> Result<Identifier> {
    Identifier::try_from(name.to_string())
        .map_err(|_| unsupported!("{name} is not a valid identifier"))
}

impl<'h> Shapes<'h, Preparing<'h>> {
    pub(super) fn new(
        module: pliron::builtin::ops::ModuleOp,
        decls: &'h Declarations<'h>,
        locations: &'h crate::hir_compat::Locations<'h>,
        specialization: &'h crate::engine::Specialization<'h>,
        layouts: (
            &'h mut crate::engine::types::TypeTable,
            perry_mir::RecordLayouts,
        ),
    ) -> Self {
        Shapes {
            records: layouts.1,
            specialization,
            types: Preparing {
                source: layouts.0,
                wit_input: false,
                resolved: Default::default(),
                timer: None,
                applications: Vec::new(),
                projections: HashMap::new(),
                union_records: HashMap::new(),
            },
            module,
            foreign_wrappers: HashMap::new(),
            promise_coercions: HashMap::new(),
            globals: {
                let mut globals: Vec<_> = (specialization.instances.locals.rows.iter())
                    .filter(|local| local.flags.contains(LocalFlags::GLOBAL_SLOT))
                    .map(|local| (local.id, None))
                    .collect();
                globals.sort_unstable_by_key(|&(id, _)| id);
                globals
            },
            decls,
            callables: Default::default(),
            class_records: HashMap::default(),
            locations,
            bindings: None,
        }
    }

    pub(super) fn prepare(mut self, ctx: &Context) -> Shapes<'h> {
        self.types.source.intern_imports(ctx, self.decls.world);
        self.plan_union_records(ctx);
        let mut bindings = crate::engine::types::IdxVec::default();
        for ty in self.types.source.ids() {
            let value = self.resolved_binding(ctx, ty);
            bindings.push(value);
        }
        Shapes {
            types: Prepared {
                source: self.types.source,
                bindings,
            },
            records: self.records,
            specialization: self.specialization,
            module: self.module,
            foreign_wrappers: self.foreign_wrappers,
            promise_coercions: self.promise_coercions,
            globals: self.globals,
            decls: self.decls,
            callables: self.callables,
            class_records: self.class_records,
            locations: self.locations,
            bindings: self.bindings,
        }
    }
}

impl<'h, T> Shapes<'h, T> {
    pub(super) fn local_name(&self, id: perry_hir::types::LocalId) -> Option<&str> {
        let span = self.specialization.instances.locals.row(id)?.span?;
        self.locations
            .source_at(span.lo.0)?
            .get(..span.hi.0.checked_sub(span.lo.0)? as usize)
    }

    pub(super) fn annotate_local(
        &self,
        error: Diagnostic,
        id: perry_hir::types::LocalId,
    ) -> Diagnostic {
        match self
            .specialization
            .instances
            .locals
            .row(id)
            .and_then(|r| r.span)
        {
            Some(span) => error.with_fallback_span(self.locations.span(span)),
            None => error,
        }
    }

    pub(super) fn annotate_byte_offset(
        &self,
        error: Diagnostic,
        byte_offset: u32,
        len: u32,
    ) -> Diagnostic {
        error.with_fallback_span(self.locations.offset_span(byte_offset, len))
    }

    fn annotate_site(
        &self,
        error: Diagnostic,
        span: Option<perry_wit_diagnostics::SourceSpan>,
    ) -> Diagnostic {
        let Some(site) = span else {
            return error;
        };
        match error.span() {
            None => error.with_span(site),
            Some(inner)
                if inner.file != site.file
                    || inner.start_byte < site.start_byte
                    || inner.end_byte > site.end_byte =>
            {
                error.with_spanned_note(site, "called from here")
            }
            Some(_) => error,
        }
    }

    pub(super) fn annotate_call(&self, error: Diagnostic, byte_offset: u32) -> Diagnostic {
        self.annotate_site(error, self.locations.call_span(byte_offset))
    }

    pub(super) fn annotate_member(&self, error: Diagnostic, byte_offset: u32) -> Diagnostic {
        self.annotate_site(error, self.locations.member_span(byte_offset))
    }

    pub(super) fn has_function(&self, name: &str) -> bool {
        self.specialization
            .bodies
            .functions
            .values()
            .any(|f| f.name == name)
    }
}

impl<'h, T> Shapes<'h, T> {
    /// The global slot of module binding `id`: `None` for a function-local binding, and
    /// `Some(None)` until a function declares its layout.
    pub(super) fn global(
        &self,
        id: perry_hir::types::LocalId,
    ) -> Option<Option<LocalBinding<TypeHandle>>> {
        let at = self.globals.binary_search_by_key(&id, |&(id, _)| id).ok()?;
        self.globals.get(at).map(|&(_, binding)| binding)
    }

    pub(super) fn global_mut(
        &mut self,
        id: perry_hir::types::LocalId,
    ) -> Option<&mut Option<LocalBinding<TypeHandle>>> {
        let at = self.globals.binary_search_by_key(&id, |&(id, _)| id).ok()?;
        self.globals.get_mut(at).map(|(_, binding)| binding)
    }

    /// The module bindings shared through global slots, in `LocalId` order.
    pub(super) fn global_bindings(
        &self,
    ) -> impl Iterator<Item = (perry_hir::types::LocalId, Option<LocalBinding<TypeHandle>>)> + '_
    {
        self.globals.iter().copied()
    }

    pub(super) fn deferred_storage(
        &self,
        ctx: &mut Context,
        flags: crate::engine::types::LocalFlags,
        ty: TypeHandle,
    ) -> Option<TypeHandle> {
        (flags.contains(crate::engine::types::LocalFlags::DEFERRED)
            && !perry_mir::admits_undefined(ctx, ty)
            && !ty.deref(ctx).is::<perry_mir::JsonType>())
        .then(|| crate::lower::coerce::admitting(ctx, ty, perry_mir::Absence::Undefined))
    }

    pub(super) fn class_of_type(
        &self,
        ctx: &Context,
        ty: TypeHandle,
    ) -> Option<crate::shapes::ClassShape<'h>> {
        let inner = crate::lower::present_type(ctx, ty);
        self.class_records.get(&inner).copied()
    }

    pub(super) fn static_field(
        &self,
        site: &perry_hir::ir::Expr,
        class: &str,
        name: &str,
    ) -> Result<perry_hir::types::LocalId> {
        self.specialization
            .instances
            .expressions()
            .static_field(site)
            .map(|local| self.specialization.instances.locals.rows[local].id)
            .ok_or_else(|| {
                diag!(
                    codes::TYPE_MISMATCH,
                    "static field {class}.{name} not found"
                )
            })
    }

    /// Whether the static field `site` accesses holds one known function, which it stores as
    /// nothing.
    pub(super) fn erased_static(&self, site: &perry_hir::ir::Expr) -> bool {
        let specialization = self.specialization;
        let local = (specialization.instances.expressions().static_field(site))
            .and_then(|local| specialization.instances.locals.rows.get(local));
        local.is_some_and(|local| {
            specialization
                .bodies
                .static_fields
                .iter()
                .any(|&(id, storage)| {
                    id == local.id
                        && matches!(storage, Some(crate::engine::Storage::ErasedFunction(_)))
                })
        })
    }

    pub(super) fn is_builtin(&self, constructor: &perry_hir::ir::Expr) -> bool {
        self.symbol(constructor)
            .and_then(|s| s.declaration())
            .is_none()
    }

    pub(super) fn symbol(&self, expr: &perry_hir::ir::Expr) -> Option<&crate::shapes::Symbol<'h>> {
        self.specialization
            .instances
            .expressions()
            .symbol(self.decls, expr)
    }
}

impl Shapes<'_, Preparing<'_>> {
    pub(super) fn named(&mut self, ctx: &Context, name: TypeName) -> Result<TypeHandle> {
        self.resolve_named(ctx, name)
            .map_err(|error| error.with_fallback_span(self.locations.type_span(name.get(ctx))))
    }
}

impl<'h> Shapes<'h> {
    pub(super) fn resolved_binding(&self, ty: Ty) -> Result<BindingType> {
        self.types.bindings[ty].clone()
    }

    pub(super) fn storage_binding(
        &mut self,
        ctx: &Context,
        storage: crate::engine::Storage,
    ) -> Result<BindingType> {
        use crate::engine::{Storage, types::Ty};
        let ty = match storage {
            Storage::UnusedArgument | Storage::ErasedFunction(_) => {
                return Err(Diagnostic::internal("erased value has no storage"));
            }
            Storage::Value(ty) => return self.resolved_binding(ty),
            Storage::Promise(ty) => PromiseType::get(
                ctx,
                self.resolved_binding(if ty == Ty::BOTTOM { Ty::VOID } else { ty })?
                    .carrier,
            )
            .into(),
            Storage::Boxed { ty, init } => {
                self.box_layout(ctx, ty, init.admits_undefined())?.0.into()
            }
        };
        Ok(BindingType::plain(ty))
    }

    pub(super) fn box_layout(
        &mut self,
        ctx: &Context,
        ty: Ty,
        deferred: bool,
    ) -> Result<(TypedHandle<RecordType>, TypeHandle)> {
        let binding = self.resolved_binding(ty)?;
        let value = if deferred {
            crate::lower::coerce::admitting(ctx, binding.carrier, perry_mir::Absence::Undefined)
        } else {
            binding.expected_type(ctx)
        };
        Ok((self.mir_record(ctx, vec![("v".into(), value)])?, value))
    }
}

impl<'h, T> Shapes<'h, T> {
    pub(super) fn environment(
        &self,
        identity: crate::engine::types::FuncIdentity,
    ) -> Result<&'h crate::engine::Environment> {
        self.specialization
            .instances
            .environments
            .get(&identity)
            .ok_or_else(|| Diagnostic::internal("missing closure environment layout"))
    }
}

impl Shapes<'_> {
    pub(super) fn define_environments(&mut self, ctx: &Context) -> Result<()> {
        let plans = &self.specialization.instances;
        for (identity, layout) in &plans.environments {
            let record = layout.record;
            let fields = plans.environment_fields[layout.fields]
                .iter()
                .enumerate()
                .map(|(slot, field)| {
                    let name = match field {
                        crate::engine::EnvironmentField::Unit => "_u".to_owned(),
                        _ => format!("c{slot}"),
                    };
                    Ok((
                        name,
                        self.storage_binding(ctx, field.storage())
                            .map_err(|error| {
                                use crate::engine::boundary::TemplateKind;
                                match (field, self.specialization.templates[identity.template].kind)
                                {
                                    (crate::engine::EnvironmentField::Capture { local, .. }, _) => {
                                        self.annotate_local(error, *local)
                                    }
                                    (
                                        _,
                                        TemplateKind::PromiseResolve(site)
                                        | TemplateKind::PromiseReject(site),
                                    ) => self.locations.annotate_call(error, site.offset),
                                    _ => error,
                                }
                            })?
                            .expected_type(ctx),
                    ))
                })
                .collect::<Result<_>>()?;
            let name = record.deref(ctx).name().clone();
            RecordType::get(ctx, name, Some(fields)).to_diag(ctx)?;
        }
        Ok(())
    }
}

impl<'h> Shapes<'h, Preparing<'_>> {
    fn resolve_named(&mut self, ctx: &Context, id: TypeName) -> Result<TypeHandle> {
        if let Some(declaration) = self.decls.declaration(id) {
            let args = self.types.source.type_list(&[]);
            return self.generic(ctx, (id, args), Some(declaration));
        }
        let name = id.get(ctx);
        if let Some(entry) = self.decls.symbol(id).and_then(|s| s.foreign) {
            return self.foreign_value_type(ctx, entry);
        }
        if let Some(ty) = perry_mir::builtin_value_type(ctx, name) {
            return Ok(ty);
        }
        if self.decls.world.function(name).is_some() {
            bail_diag!(
                codes::TYPE_MISMATCH,
                "foreign function cannot be used as a value type"
            );
        }
        if let Some(entry) = self.decls.world.foreign().get(name.as_str()) {
            return self.foreign_value_type(ctx, entry);
        }
        bail_diag!(codes::UNSUPPORTED_TYPE, "type {name} is not supported yet")
    }

    fn record_fields(
        &mut self,
        ctx: &Context,
        properties: &[ObjectProp],
        visiting: &mut Vec<LocId>,
    ) -> Result<Vec<(String, TypeHandle)>> {
        properties
            .iter()
            .map(|p| {
                let name = self.types.source.name_str(p.name).to_owned();
                let field = self
                    .project_type(ctx, p.ty, visiting)
                    .map_err(|e| e.with_note(format!("in field '{name}'")))?;
                let carrier = if p.optional {
                    OptionalType::get(ctx, field.carrier).into()
                } else {
                    field.expected_type(ctx)
                };
                Ok((name, carrier))
            })
            .collect()
    }

    fn declared_record(
        &mut self,
        ctx: &Context,
        props: PropertiesId,
        class: Option<(InstanceKey, crate::shapes::ClassShape<'h>)>,
    ) -> Result<TypeHandle> {
        let props = if class.is_none() {
            self.types
                .union_records
                .get(&props)
                .copied()
                .unwrap_or(props)
        } else {
            props
        };
        let mut fields = self.types.source.object_slice(props).to_vec();
        let identity = if let Some((key, class)) = class {
            if !matches!(class, crate::shapes::ClassShape::Instance(c) if c.direct_constructor) {
                for field in &mut fields {
                    field.optional = true;
                }
            }
            // A field whose type only values determine, and that no value reached, holds nothing:
            // values written to it would have given it their type.
            for field in &mut fields {
                if self.types.source.is_open(field.ty)
                    || matches!(self.types.source.kind(field.ty), TyKind::Signature { .. })
                {
                    field.ty = Ty::VOID;
                }
            }
            ShapeKey::Application(key)
        } else {
            for field in &mut fields {
                field.readonly = false;
            }
            fields.sort_unstable_by_key(|p| self.types.source.name_str(p.name));
            ShapeKey::Structural(self.types.source.intern_properties(&fields))
        };
        let identity = (identity, self.types.wit_input);
        if let Some(slot) = self.types.projections.get_mut(&identity) {
            if let Some(record) = *slot {
                return Ok(record);
            }
            let record = self
                .records
                .fresh(ctx, RecordKind::Object, None)
                .to_diag(ctx)?;
            *slot = Some(record.into());
            return Ok(record.into());
        }
        self.types.projections.insert(identity, None);
        let fields = self.record_fields(ctx, &fields, &mut Vec::new());
        let recursive = self.types.projections.remove(&identity).flatten();
        let fields = fields?;
        let record = match recursive {
            Some(record) => {
                let name = TypedHandle::<RecordType>::from_handle(record, ctx)
                    .to_diag(ctx)?
                    .deref(ctx)
                    .name()
                    .clone();
                RecordType::get(ctx, name, Some(fields)).to_diag(ctx)?
            }
            None if class.is_some() => self
                .records
                .fresh(ctx, RecordKind::Object, Some(fields))
                .to_diag(ctx)?,
            None => self.mir_record(ctx, fields)?,
        };
        self.types.projections.insert(identity, Some(record.into()));
        if !self.types.wit_input
            && let Some((_, class)) = class
        {
            self.class_records.insert(record.into(), class);
        }
        Ok(record.into())
    }
}

impl<'h, T> Shapes<'h, T> {
    /// A record from MIR field types, in any order.
    pub(super) fn mir_record(
        &mut self,
        ctx: &Context,
        fields: Vec<(String, TypeHandle)>,
    ) -> Result<TypedHandle<RecordType>> {
        self.records
            .structural(ctx, RecordKind::Object, fields)
            .to_diag(ctx)
    }

    pub(super) fn positional_record(
        &mut self,
        ctx: &Context,
        kind: RecordKind,
        types: impl IntoIterator<Item = TypeHandle>,
    ) -> Result<TypedHandle<RecordType>> {
        let fields = types
            .into_iter()
            .enumerate()
            .map(|(i, ty)| (format!("_{i}"), ty))
            .collect();
        self.records.structural(ctx, kind, fields).to_diag(ctx)
    }
}
