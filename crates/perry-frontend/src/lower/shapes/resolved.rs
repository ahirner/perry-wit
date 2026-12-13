//! Project specialized storage types into MIR carriers.
use super::*;
use crate::engine::types::{CellKind, Idx, LocId, Ty, TyKind};

impl Shapes<'_, Preparing<'_>> {
    pub(in crate::lower) fn resolved_binding(
        &mut self,
        ctx: &Context,
        ty: Ty,
    ) -> Result<BindingType> {
        let view = usize::from(self.types.wit_input);
        if let Some(&Some(binding)) = self.types.resolved[view].get(ty.index()) {
            return Ok(binding);
        }
        let binding = self.project_type(ctx, ty, &mut Vec::new())?;
        let column = &mut self.types.resolved[view];
        if column.len() <= ty.index() {
            column.resize(ty.index() + 1, None);
        }
        column[ty.index()] = Some(binding);
        Ok(binding)
    }
}

impl Shapes<'_> {
    pub(in crate::lower) fn native_param(
        &self,
        param: crate::engine::NativeParam,
    ) -> Result<(BindingType, bool)> {
        Ok(match param {
            crate::engine::NativeParam::Value(ty)
            | crate::engine::NativeParam::Argument { ty, .. }
            | crate::engine::NativeParam::Rest { ty, .. } => {
                (self.resolved_binding(ty)?, ty == Ty::NEVER)
            }
            crate::engine::NativeParam::Environment(id) => (
                BindingType::plain(self.environment(id)?.record.into()),
                false,
            ),
        })
    }

    pub(in crate::lower) fn function_result(
        &self,
        function: &crate::source::InstanceFunction<'_>,
    ) -> Result<(Option<BindingType>, bool)> {
        let declaration = &self.specialization.templates[function.template];
        let ty = match function.result {
            crate::engine::InstanceResult::Value(ty) => ty,
            crate::engine::InstanceResult::ErasedFunction => Ty::VOID,
            crate::engine::InstanceResult::Source => declaration.result,
        };
        Ok((
            self.solved_result(ty, declaration.is_async)?,
            ty == Ty::NEVER,
        ))
    }

    pub(in crate::lower) fn solved_result(
        &self,
        ty: Ty,
        is_async: bool,
    ) -> Result<Option<BindingType>> {
        if !is_async {
            return (ty != Ty::VOID)
                .then(|| self.resolved_binding(ty))
                .transpose();
        }
        let inner = match self.types.source.kind(ty) {
            TyKind::Promise(inner, _) => inner,
            TyKind::Cell {
                loc,
                kind: CellKind::Promise,
            } => self.specialization.locations[loc],
            _ => ty,
        };
        let settled = self
            .resolved_binding(if inner == Ty::BOTTOM { Ty::VOID } else { inner })?
            .carrier;
        Ok(Some(BindingType::plain(settled)))
    }
}

impl Shapes<'_, Preparing<'_>> {
    pub(super) fn project_type(
        &mut self,
        ctx: &Context,
        ty: Ty,
        visiting: &mut Vec<LocId>,
    ) -> Result<BindingType> {
        let facts = self.specialization;
        let slot = |this: &mut Self, ty, visiting: &mut Vec<LocId>| {
            if this
                .types
                .source
                .is_zero_sized_func(ty, &facts.capture_free)
            {
                Ok(BindingType::plain(FP64Type::get(ctx).into()))
            } else {
                this.project_type(ctx, ty, visiting)
            }
        };
        let promise = |this: &mut Self, inner, visiting: &mut Vec<LocId>| -> Result<TypeHandle> {
            let inner = if inner == Ty::BOTTOM { Ty::VOID } else { inner };
            Ok(PromiseType::get(
                ctx,
                this.project_view(ctx, inner, visiting, this.types.wit_input)?,
            )
            .into())
        };
        let dict = |this: &mut Self, inner, visiting: &mut Vec<LocId>| -> Result<TypeHandle> {
            let value = this.project_type(ctx, inner, visiting)?.carrier;
            let entry = this.positional_record(
                ctx,
                RecordKind::DictionaryEntry,
                [StringType::get(ctx).into(), value],
            )?;
            Ok(ArrayType::get(ctx, entry.into()).into())
        };
        let kind = self.types.source.kind(ty);
        let carrier = match kind {
            TyKind::Open | TyKind::Bottom => return Err(missing_type_annotation()),
            TyKind::Void | TyKind::Never => crate::lower::coerce::void_type(ctx),
            TyKind::Null => {
                OptionalType::get_with(ctx, FP64Type::get(ctx).into(), perry_mir::Absence::Null)
                    .into()
            }
            TyKind::Number | TyKind::Int32 => FP64Type::get(ctx).into(),
            TyKind::Integer(domain) => return Ok(BindingType::integer(ctx, domain)),
            TyKind::BigInt => perry_mir::BigIntType::get(ctx).into(),
            TyKind::String => StringType::get(ctx).into(),
            TyKind::Boolean | TyKind::BooleanLiteral(_) => {
                IntegerType::get(ctx, 1, Signedness::Signless).into()
            }
            TyKind::BoxedReason => {
                return Err(perry_wit_diagnostics::Diagnostic::internal(
                    "an exception reason summary reached a value layout",
                ));
            }
            TyKind::ClassConstructor(_) | TyKind::Dynamic => perry_mir::JsonType::get(ctx).into(),
            TyKind::Timer => {
                if let Some(timer) = self.types.timer {
                    timer
                } else {
                    let fields = vec![
                        (
                            "cancelled".into(),
                            IntegerType::get(ctx, 1, Signedness::Signless).into(),
                        ),
                        ("signal".into(), perry_mir::AbortSignalType::get(ctx).into()),
                    ];
                    let timer = self
                        .records
                        .fresh(ctx, RecordKind::Object, Some(fields))
                        .to_diag(ctx)?
                        .into();
                    self.types.timer = Some(timer);
                    timer
                }
            }
            TyKind::Regex(_) => perry_mir::RegexType::get(ctx).into(),
            TyKind::WitCarrier(carrier) => carrier,
            TyKind::Variant(span) => {
                let cases = self.types.source.variant_cases(span).to_vec();
                self.variant_layout(ctx, cases, visiting)?
            }
            TyKind::Symbol => perry_mir::JsonType::get(ctx).into(),
            TyKind::Named(id) | TyKind::Generic { base: id, .. }
                if matches!(id.get(ctx).as_str(), "WeakMap" | "WeakSet")
                    && self.decls.symbol(id).is_none() =>
            {
                perry_mir::WeakCollectionType::get(ctx).into()
            }
            TyKind::NumberLiteral(_) => FP64Type::get(ctx).into(),
            TyKind::Literal(_) => StringType::get(ctx).into(),
            TyKind::Signature { .. } => perry_mir::JsonType::get(ctx).into(),
            TyKind::TypeVar(id) => bail_diag!(
                codes::UNSUPPORTED_TYPE,
                "type TypeVar({:?}) is not supported yet",
                id.get(ctx)
            ),
            TyKind::Named(id) => {
                if let Some(domain) = self.types.source.integer_domain(ctx, self.decls, ty) {
                    return Ok(BindingType::integer(ctx, domain));
                }
                self.named(ctx, id)?
            }
            TyKind::ClassInst(id) => self.named(
                ctx,
                TypeName::new(ctx, facts.bodies.classes[id].name.to_owned()),
            )?,
            TyKind::Array(_) | TyKind::Tuple(_)
                if let Some(loc) = self.types.source.tracked_array(ty).or_else(|| {
                    self.types
                        .source
                        .tuple_layout(ty)
                        .filter(|&loc| facts.locations[loc] != Ty::BOTTOM)
                }) =>
            {
                if visiting.contains(&loc) {
                    return Err(missing_type_annotation());
                }
                visiting.push(loc);
                let resolved = facts.locations[loc];
                let carrier = ArrayType::get(ctx, slot(self, resolved, visiting)?.carrier).into();
                visiting.pop();
                carrier
            }
            TyKind::Array(elem) => ArrayType::get(ctx, slot(self, elem, visiting)?.carrier).into(),
            TyKind::Promise(inner, _) => promise(self, inner, visiting)?,
            TyKind::Tuple(span) => {
                let elements = self.types.source.ty_slice(span).to_vec();
                let fields = elements
                    .into_iter()
                    .map(|elem| Ok(slot(self, elem, visiting)?.expected_type(ctx)))
                    .collect::<Result<Vec<_>>>()?;
                self.positional_record(ctx, RecordKind::Tuple, fields)?
                    .into()
            }
            TyKind::Object { props, index: None }
                if self.types.source.record_layout(props).is_some() =>
            {
                self.declared_record(ctx, props, None)?
            }
            TyKind::Object { props, index } => {
                let mut fields: Vec<_> = {
                    let types = &self.types.source;
                    types
                        .object_slice(props)
                        .iter()
                        .filter(|p| !types.is_zero_sized_func(p.ty, &facts.capture_free))
                        .copied()
                        .collect()
                };
                if self.types.source.is_open(ty) {
                    let types = &self.types.source;
                    fields.sort_unstable_by_key(|p| types.name_str(p.name));
                }
                if let Some(index) = index {
                    if fields.is_empty() {
                        dict(self, index, visiting)?
                    } else {
                        perry_mir::JsonType::get(ctx).into()
                    }
                } else {
                    let fields = self.record_fields(ctx, &fields, visiting)?;
                    self.mir_record(ctx, fields)?.into()
                }
            }
            TyKind::Cell { loc, kind } => {
                if visiting.contains(&loc) {
                    return match kind {
                        CellKind::Dict => {
                            Ok(BindingType::plain(self.mir_record(ctx, Vec::new())?.into()))
                        }
                        _ => Err(missing_type_annotation()),
                    };
                }
                visiting.push(loc);
                let elem = facts.locations[loc];
                let carrier = match kind {
                    CellKind::Array | CellKind::LocalArray => {
                        ArrayType::get(ctx, slot(self, elem, visiting)?.carrier).into()
                    }
                    CellKind::Promise => promise(self, elem, visiting)?,
                    CellKind::Dict
                        if self
                            .types
                            .source
                            .is_valid_dict_value(elem, facts.dict_reads.contains(loc.index())) =>
                    {
                        dict(self, elem, visiting)?
                    }
                    CellKind::Dict => self.mir_record(ctx, Vec::new())?.into(),
                };
                visiting.pop();
                carrier
            }
            TyKind::Func(_) | TyKind::Union(_)
                if let Some(callable) = self.callable_type(ctx, ty)? =>
            {
                callable
            }
            TyKind::Caught(_) => perry_mir::ExceptionType::get(ctx).into(),
            TyKind::Generic { base, args } => {
                let name = base.get(ctx);
                let declaration = self.decls.declaration(base);
                if (declaration.is_none() || name == "WitInput")
                    && let Some(carrier) = self.builtin_generic(ctx, name, args, visiting)?
                {
                    carrier
                } else {
                    self.generic(ctx, (base, args), declaration)?
                }
            }
            TyKind::Union(span) => {
                let members = self.types.source.ty_slice(span).to_vec();
                self.solved_union(ctx, &members, visiting)?
            }
            TyKind::Func(_) => {
                perry_wit_diagnostics::bail_internal!("missing function value layout")
            }
        };
        let carrier = if self.types.wit_input
            && perry_mir::absence(ctx, carrier).is_some_and(|states| states.admits_null())
        {
            super::super::coerce::admitting(ctx, carrier, perry_mir::Absence::Undefined)
        } else if self.types.wit_input && carrier.deref(ctx).is::<perry_mir::BytesType>() {
            perry_mir::ByteInputType::get(ctx).into()
        } else {
            carrier
        };
        Ok(BindingType::plain(carrier))
    }

    pub(super) fn project_view(
        &mut self,
        ctx: &Context,
        ty: Ty,
        visiting: &mut Vec<LocId>,
        wit_input: bool,
    ) -> Result<TypeHandle> {
        let previous = std::mem::replace(&mut self.types.wit_input, wit_input);
        let binding = self.project_type(ctx, ty, visiting);
        self.types.wit_input = previous;
        binding.map(|binding| binding.carrier)
    }
}
