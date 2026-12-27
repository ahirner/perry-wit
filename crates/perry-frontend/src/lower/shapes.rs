//! Map frontend declarations and record identities to MIR representations.
//!
//! Frontend record identities map to carriers; object construction evaluates fields in source order.
use crate::lower::{
    CellLayout, Diagnostic, Result, codes, diag, missing_type_annotation, unsupported,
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
use crate::engine::types::{Callee, FuncIdentity, Layout, ObjectProp, PropertiesId, Ty};
use crate::shapes::Declarations;
use crate::source::InstanceClass;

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
    Class(crate::engine::types::ClassInstId),
    Structural(PropertiesId),
    Captures(FuncIdentity),
}

#[derive(Clone, Copy)]
pub(super) struct Environment {
    pub(super) fields: crate::engine::types::EnvFieldSpan,
    pub(super) record: TypedHandle<RecordType>,
}

pub(super) struct Prepared<'h> {
    pub(super) source: &'h crate::engine::types::TypeTable,
    environments: Vec<TypedHandle<RecordType>>,
    bindings: crate::engine::types::IdxVec<Ty, Result<BindingType>>,
}

pub(super) struct Preparing<'h> {
    source: &'h mut crate::engine::types::TypeTable,
    resolved: Vec<Option<BindingType>>,
    timer: Option<TypeHandle>,
    projections: HashMap<ShapeKey, Option<TypedHandle<RecordType>>>,
}

pub(super) struct Shapes<'h, T = Prepared<'h>> {
    pub(super) specialization: &'h crate::engine::Specialization<'h>,
    pub(super) records: perry_mir::RecordLayouts,
    pub(super) types: T,
    pub(super) module: pliron::builtin::ops::ModuleOp,
    pub(super) foreign_wrappers: HashMap<(&'h str, Vec<TypeHandle>), Identifier>,
    pub(super) promise_coercions:
        HashMap<(TypeHandle, TypeHandle, crate::source::Adoption), Identifier>,
    pub(super) decls: &'h Declarations<'h>,
    callables: crate::engine::BitSet,
    pub(super) class_records: HashMap<TypeHandle, &'h InstanceClass<'h>>,
    pub(super) locations: &'h crate::hir_compat::Locations<'h>,
    pub(super) bindings: super::bindings::Bindings<'h>,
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
        source: &'h mut crate::engine::types::TypeTable,
    ) -> Self {
        Shapes {
            records: Default::default(),
            specialization,
            types: Preparing {
                source,
                resolved: Vec::new(),
                timer: None,
                projections: HashMap::new(),
            },
            module,
            foreign_wrappers: HashMap::new(),
            promise_coercions: HashMap::new(),
            decls,
            callables: Default::default(),
            class_records: HashMap::default(),
            locations,
            bindings: super::bindings::Bindings::new(&specialization.instances.locals),
        }
    }

    pub(super) fn prepare(mut self, ctx: &Context) -> Result<Shapes<'h>> {
        self.types.source.intern_imports(ctx, self.decls.world);
        let environments = self
            .specialization
            .instances
            .environments
            .keys()
            .map(|&identity| self.capture_record(ctx, identity))
            .collect::<Result<Vec<_>>>()?;
        let mut bindings = crate::engine::types::IdxVec::default();
        for ty in self.types.source.ids() {
            let value = self.resolved_binding(ctx, ty);
            bindings.push(value);
        }
        Ok(Shapes {
            types: Prepared {
                environments,
                source: self.types.source,
                bindings,
            },
            records: self.records,
            specialization: self.specialization,
            module: self.module,
            foreign_wrappers: self.foreign_wrappers,
            promise_coercions: self.promise_coercions,
            decls: self.decls,
            callables: self.callables,
            class_records: self.class_records,
            locations: self.locations,
            bindings: self.bindings,
        })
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

    pub(super) fn storage_binding(
        &mut self,
        ctx: &Context,
        storage: crate::engine::Storage,
    ) -> Result<BindingType> {
        self.project_storage(ctx, storage, |shapes, ty| shapes.resolved_binding(ty))
    }

    pub(super) fn box_layout(
        &mut self,
        ctx: &Context,
        ty: Ty,
        id: perry_hir::types::LocalId,
    ) -> Result<(CellLayout, TypeHandle)> {
        self.cell(ctx, self.resolved_binding(ty)?, id)
    }

    pub(super) fn environment(&self, identity: FuncIdentity) -> Result<Environment> {
        let (index, _, &fields) = self
            .specialization
            .instances
            .environments
            .get_full(&identity)
            .ok_or_else(|| Diagnostic::internal("missing closure environment layout"))?;
        Ok(Environment {
            fields,
            record: self.types.environments[index],
        })
    }

    pub(super) fn callable_environment(&self, identity: FuncIdentity) -> Option<TypeHandle> {
        let environments = &self.specialization.instances.environments;
        let index = environments.get_index_of(&identity)?;
        Some(self.types.environments[index].into())
    }
}

impl<T> Shapes<'_, T> {
    fn project_storage(
        &mut self,
        ctx: &Context,
        storage: crate::engine::Storage,
        resolve: impl FnOnce(&mut Self, Ty) -> Result<BindingType>,
    ) -> Result<BindingType> {
        use crate::engine::Storage;
        let ty = match storage {
            Storage::UnusedArgument | Storage::ErasedFunction { .. } => {
                return Err(Diagnostic::internal("erased value has no storage"));
            }
            Storage::Value(ty) => return resolve(self, ty),
            Storage::Boxed { ty, local } => {
                let binding = resolve(self, ty)?;
                self.cell(ctx, binding, local)?.0.record.into()
            }
        };
        Ok(BindingType::plain(ty))
    }

    fn cell(
        &mut self,
        ctx: &Context,
        binding: BindingType,
        id: perry_hir::types::LocalId,
    ) -> Result<(CellLayout, TypeHandle)> {
        let local = self.specialization.instances.local(id)?;
        let value = if local.starts_undefined() {
            crate::lower::coerce::admitting(ctx, binding.carrier, perry_mir::Absence::Undefined)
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
                record: self.mir_record(ctx, fields)?,
                guard,
            },
            value,
        ))
    }
}

impl Shapes<'_, Preparing<'_>> {
    fn capture_record(
        &mut self,
        ctx: &Context,
        identity: FuncIdentity,
    ) -> Result<TypedHandle<RecordType>> {
        self.record(ctx, ShapeKey::Captures(identity), |this| {
            let plans = &this.specialization.instances;
            let fields = plans.environments[&identity];
            plans.environment_fields[fields]
                .iter()
                .enumerate()
                .map(|(slot, field)| {
                    let name = match field {
                        crate::engine::EnvironmentField::Unit => "_u".to_owned(),
                        _ => format!("c{slot}"),
                    };
                    Ok((
                        name,
                        this.project_storage(ctx, field.storage(), |shapes, ty| {
                            shapes.resolved_binding(ctx, ty)
                        })
                        .map_err(|error| {
                            use crate::engine::boundary::TemplateKind;
                            match (field, this.specialization.templates[identity.template].kind) {
                                (crate::engine::EnvironmentField::Capture { local, .. }, _) => {
                                    this.annotate_local(error, *local)
                                }
                                (_, TemplateKind::Settler { offset, .. }) => {
                                    this.locations.annotate_call(error, offset)
                                }
                                _ => error,
                            }
                        })?
                        .expected_type(ctx),
                    ))
                })
                .collect()
        })
    }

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

    fn structural_record(&mut self, ctx: &Context, props: PropertiesId) -> Result<TypeHandle> {
        let mut fields = self.types.source.object_slice(props).to_vec();
        let capture_free = &self.specialization.capture_free;
        fields.retain(|p| p.optional || !self.types.source.is_zero_sized_func(p.ty, capture_free));
        for field in &mut fields {
            field.readonly = false;
        }
        fields.sort_unstable_by_key(|p| self.types.source.name_str(p.name));
        let identity = ShapeKey::Structural(self.types.source.intern_properties(&fields));
        self.record(ctx, identity, |this| {
            this.record_fields(ctx, &fields, &mut Vec::new())
        })
        .map(Into::into)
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
                let optional = !class.direct_constructor;
                self.types.source.property(&field.name, ty, optional)
            })
            .collect();
        let record = self
            .record(ctx, ShapeKey::Class(id), |this| {
                this.record_fields(ctx, &fields, &mut Vec::new())
            })?
            .into();
        self.class_records.insert(record, class);
        Ok(record)
    }

    fn record(
        &mut self,
        ctx: &Context,
        identity: ShapeKey,
        project: impl FnOnce(&mut Self) -> Result<Vec<(String, TypeHandle)>>,
    ) -> Result<TypedHandle<RecordType>> {
        if let Some(slot) = self.types.projections.get_mut(&identity) {
            if let Some(record) = *slot {
                return Ok(record);
            }
            let record = self
                .records
                .fresh(ctx, RecordKind::Object, None)
                .to_diag(ctx)?;
            *slot = Some(record);
            return Ok(record);
        }
        self.types.projections.insert(identity, None);
        let fields = project(self);
        let recursive = self.types.projections.remove(&identity).flatten();
        let fields = fields?;
        let record = match (recursive, identity) {
            (Some(record), _) => {
                let name = record.deref(ctx).name().clone();
                RecordType::get(ctx, name, Some(fields)).to_diag(ctx)?
            }
            (None, ShapeKey::Class(_)) => self
                .records
                .fresh(ctx, RecordKind::Object, Some(fields))
                .to_diag(ctx)?,
            (None, ShapeKey::Structural(_)) => self.mir_record(ctx, fields)?,
            (None, ShapeKey::Captures(_)) => self.records.captures(ctx, fields).to_diag(ctx)?,
        };
        self.types.projections.insert(identity, Some(record));
        Ok(record)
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
