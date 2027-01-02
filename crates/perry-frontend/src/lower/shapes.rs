//! Map frontend declarations and record identities to MIR representations.
//!
//! Frontend record identities map to carriers; object construction evaluates fields in source order.
use crate::lower::{Diagnostic, Result, codes, diag, missing_type_annotation, unsupported};
use perry_mir::{
    ArrayType, OptionalType, PlironResultExt as _, PromiseType, RecordKind, RecordType,
    StaticFunctionType, StringType, VariantType,
};
use pliron::{
    builtin::types::{FP64Type, IntegerType, Signedness},
    context::Context,
    identifier::Identifier,
    r#type::{TypeHandle, TypedHandle},
};
use std::collections::HashMap;

mod collection_types;
use crate::engine::program::InstanceClass;
use crate::engine::types::{Callee, Layout, ObjectProp, PropertiesId, Ty, WitView};
use crate::shapes::Declarations;
use crate::wit::WitResult;
pub(super) use collection_types::{CollectionLayout, dict_entry_types, iterable_record};

mod representation;
mod resolved;
mod unions;

#[derive(Clone, Copy)]
pub(super) struct CellLayout {
    pub(super) record: TypedHandle<RecordType>,
    pub(super) guard: Option<crate::engine::types::NameId>,
}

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
    Class(crate::engine::types::ClassInstId),
    Structural(PropertiesId),
}

pub(super) struct Prepared<'h> {
    pub(super) source: &'h crate::engine::types::TypeTable,
    bindings: crate::engine::types::IdxVec<Ty, Result<BindingType>>,
}

pub(super) struct Preparing<'h> {
    source: &'h mut crate::engine::types::TypeTable,
    resolved: Vec<Option<BindingType>>,
    timer: Option<TypeHandle>,
    projections: HashMap<ShapeKey, Option<TypeHandle>>,
}

pub(super) struct Shapes<'h, T = Prepared<'h>> {
    specialization: &'h crate::engine::Specialization<'h>,
    records: perry_mir::RecordLayouts,
    pub(super) types: T,
    pub(super) decls: &'h Declarations<'h>,
    callables: crate::engine::BitSet,
    pub(super) class_records: HashMap<TypeHandle, &'h InstanceClass<'h>>,
    pub(super) locations: &'h crate::hir_compat::Locations<'h>,
}

pub(super) fn identifier(name: &str) -> Result<Identifier> {
    Identifier::try_from(name.to_string())
        .map_err(|_| unsupported!("{name} is not a valid identifier"))
}

impl<'h> Shapes<'h, Preparing<'h>> {
    pub(super) fn new(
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
                resolved: Vec::new(),
                timer: None,
                projections: HashMap::new(),
            },
            decls,
            callables: Default::default(),
            class_records: HashMap::default(),
            locations,
        }
    }

    pub(super) fn prepare(mut self, ctx: &Context) -> Shapes<'h> {
        self.types.source.intern_imports(ctx, self.decls.world);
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
            decls: self.decls,
            callables: self.callables,
            class_records: self.class_records,
            locations: self.locations,
        }
    }
}

impl<'h, T> Shapes<'h, T> {
    pub(super) fn local_name(&self, id: perry_hir::types::LocalId) -> Option<&str> {
        let span = self.specialization.instances.locals.row(id)?.span?;
        self.locations.source_text(span)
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
}

impl<'h, T> Shapes<'h, T> {
    pub(super) fn class_of_type(
        &self,
        ctx: &Context,
        ty: TypeHandle,
    ) -> Option<&'h InstanceClass<'h>> {
        let inner = crate::lower::present_type(ctx, ty);
        self.class_records.get(&inner).copied()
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

impl<'h> Shapes<'h> {
    pub(super) fn resolved_binding(&self, ty: Ty) -> Result<BindingType> {
        self.types.bindings[ty].clone()
    }

    pub(super) fn wit_carrier(
        &self,
        value: crate::wit::WitValue<'_>,
        view: WitView,
    ) -> Result<TypeHandle> {
        Ok(self
            .resolved_binding(self.types.source.imported_type(value, view)?)?
            .carrier)
    }

    pub(super) fn resource_result_type(
        &self,
        ctx: &Context,
        result: WitResult<'_>,
    ) -> Result<TypeHandle> {
        let mut payload = |wit| self.wit_carrier(wit, WitView::Boundary);
        Ok(VariantType::get(
            ctx,
            vec![
                ("ok".into(), result.ok.map(&mut payload).transpose()?),
                ("err".into(), result.err.map(payload).transpose()?),
            ],
        )
        .into())
    }

    pub(super) fn storage_binding(
        &mut self,
        ctx: &Context,
        storage: crate::engine::Storage,
    ) -> Result<BindingType> {
        use crate::engine::Storage;
        let ty = match storage {
            Storage::UnusedArgument => {
                return Err(Diagnostic::internal("unused argument has no storage"));
            }
            Storage::ErasedFunction { identity, .. } => self
                .static_function(ctx, identity)
                .ok_or_else(|| Diagnostic::internal("erased closure has no storage"))?,
            Storage::Value(ty) => return self.resolved_binding(ty),
            Storage::Boxed { ty, local } => {
                let (cell, _) = self.box_layout(ctx, ty, local)?;
                cell.record.into()
            }
        };
        Ok(BindingType::plain(ty))
    }

    pub(super) fn box_layout(
        &mut self,
        ctx: &Context,
        ty: Ty,
        id: perry_hir::types::LocalId,
    ) -> Result<(CellLayout, TypeHandle)> {
        let binding = self.resolved_binding(ty)?;
        let local = self.specialization.instances.local(id)?;
        let value = if local.starts_undefined() {
            crate::lower::carriers::admitting(ctx, binding.carrier, perry_mir::Absence::Undefined)
        } else {
            binding.expected_type(ctx)
        };
        let mut fields = Vec::new();
        let guard = local.sharing.guard();
        if guard.is_some() {
            // A successful declaration can itself store undefined.
            fields.push((
                "ready".into(),
                IntegerType::get(ctx, 1, Signedness::Signless).into(),
            ));
        }
        fields.push(("v".into(), value));
        Ok((
            CellLayout {
                record: self.mir_record(ctx, RecordKind::Object, fields)?,
                guard,
            },
            value,
        ))
    }
}

impl<'h, T> Shapes<'h, T> {
    /// The type of a function that captures nothing.
    pub(super) fn static_function(
        &self,
        ctx: &Context,
        identity: crate::engine::types::FuncIdentity,
    ) -> Option<TypeHandle> {
        let function = self.specialization.singleton(identity)?;
        Some(StaticFunctionType::get(ctx, function).into())
    }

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
            let slots = &plans.environment_fields[layout.fields];
            let fields = slots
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
                                    (_, TemplateKind::Settler { offset, .. }) => {
                                        self.locations.annotate_call(error, offset)
                                    }
                                    _ => error,
                                }
                            })?
                            .expected_type(ctx),
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            let template = &self.specialization.templates[identity.template];
            let name = record.deref(ctx).name().clone();
            RecordType::get(ctx, name, Some(fields)).to_diag(ctx)?;
            if matches!(
                template.kind,
                crate::engine::boundary::TemplateKind::Closure(_)
            ) {
                use crate::engine::EnvironmentField::{Capture, Function, Unit};
                let captures = slots.iter().map(|field| match field {
                    Capture { local, .. } | Function { local, .. } => Some(Some(*local)),
                    Unit => Some(None),
                    _ => None,
                });
                if let Some(captures) = captures.collect() {
                    let closure = perry_mir::Closure {
                        id: template.func_id,
                        captures,
                    };
                    RecordType::define_closure(ctx, record, closure).to_diag(ctx)?;
                }
            }
        }
        Ok(())
    }
}

impl<'h> Shapes<'h, Preparing<'_>> {
    fn unsupported_name(&self, name: &str) -> Diagnostic {
        diag!(codes::UNSUPPORTED_TYPE, "type {name} is not supported yet")
            .with_fallback_span(self.locations.type_span(name))
    }

    fn record_fields(
        &mut self,
        ctx: &Context,
        properties: &[ObjectProp],
        visiting: &mut Vec<Ty>,
    ) -> Result<Vec<(String, TypeHandle)>> {
        properties
            .iter()
            .map(|p| {
                let name = self.types.source.name_str(p.name).to_owned();
                if let Some(function) = self.static_property(ctx, p) {
                    return Ok((name, function));
                }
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

    /// The type of a property that can only hold one capture-free function.
    fn static_property(&self, ctx: &Context, property: &ObjectProp) -> Option<TypeHandle> {
        let identity = self.types.source.kind(property.ty).function()?;
        (!property.optional).then(|| self.static_function(ctx, identity))?
    }

    fn structural_record(&mut self, ctx: &Context, props: PropertiesId) -> Result<TypeHandle> {
        let mut fields = self.types.source.object_slice(props).to_vec();
        for field in &mut fields {
            field.readonly = false;
        }
        fields.sort_unstable_by_key(|p| self.types.source.name_str(p.name));
        let identity = ShapeKey::Structural(self.types.source.intern_properties(&fields));
        self.record(ctx, identity, &fields)
    }

    fn class_record(
        &mut self,
        ctx: &Context,
        id: crate::engine::types::ClassInstId,
    ) -> Result<TypeHandle> {
        let class = &self.specialization.bodies.classes[id];
        if class.mode.reflective() {
            return Ok(perry_mir::JsonType::get(ctx).into());
        }
        let fields: Vec<_> = (class.fields.iter())
            .map(|&(field, ty)| {
                // A field whose type only values determine, and that no value reached, holds
                // nothing: values written to it would have given it their type.
                let unknown = self.types.source.is_open(ty)
                    || matches!(
                        self.types.source.layout(ty),
                        Some(Layout::Function(Callee::Declared { .. }))
                    );
                let ty = if unknown { Ty::VOID } else { ty };
                ObjectProp {
                    optional: !class.direct_constructor,
                    ..self.types.source.property(&field.name, ty)
                }
            })
            .collect();
        let record = self.record(ctx, ShapeKey::Class(id), &fields)?;
        self.class_records.insert(record, class);
        Ok(record)
    }

    fn record(
        &mut self,
        ctx: &Context,
        identity: ShapeKey,
        fields: &[ObjectProp],
    ) -> Result<TypeHandle> {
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
        let fields = self.record_fields(ctx, fields, &mut Vec::new());
        let recursive = self.types.projections.remove(&identity).flatten();
        let fields = fields?;
        let record = match (recursive, identity) {
            (Some(record), _) => {
                let name = TypedHandle::<RecordType>::from_handle(record, ctx)
                    .to_diag(ctx)?
                    .deref(ctx)
                    .name()
                    .clone();
                RecordType::get(ctx, name, Some(fields)).to_diag(ctx)?
            }
            (None, ShapeKey::Class(_)) => self
                .records
                .fresh(ctx, RecordKind::Object, Some(fields))
                .to_diag(ctx)?,
            (None, ShapeKey::Structural(_)) => self.mir_record(ctx, RecordKind::Object, fields)?,
        };
        self.types.projections.insert(identity, Some(record.into()));
        Ok(record.into())
    }
}

impl<'h, T> Shapes<'h, T> {
    /// A record from MIR field types, in any order.
    pub(super) fn mir_record(
        &mut self,
        ctx: &Context,
        kind: RecordKind,
        fields: Vec<(String, TypeHandle)>,
    ) -> Result<TypedHandle<RecordType>> {
        self.records.structural(ctx, kind, fields).to_diag(ctx)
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
        self.mir_record(ctx, kind, fields)
    }
}
