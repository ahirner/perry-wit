//! Project specialized storage types into MIR carriers.
use super::*;
use crate::engine::types::{CellKind, Idx, LocId, Ty, TyKind};
use perry_mir::ValueKind as Kind;

impl Shapes<'_, Preparing<'_>> {
    pub(in crate::lower) fn resolved_binding(
        &mut self,
        ctx: &Context,
        ty: Ty,
    ) -> Result<BindingType> {
        let View { input, plain } = self.types.view;
        let [input, plain] = [input, plain].map(usize::from);
        if let Some(&Some(binding)) = self.types.resolved[input][plain].get(ty.index()) {
            return Ok(binding);
        }
        let binding = self.project_type(ctx, ty, &mut Vec::new())?;
        let column = &mut self.types.resolved[input][plain];
        if column.len() <= ty.index() {
            column.resize(ty.index() + 1, None);
        }
        column[ty.index()] = Some(binding);
        Ok(binding)
    }
}

impl Shapes<'_> {
    pub(in crate::lower) fn function_result(
        &self,
        function: &crate::source::InstanceFunction<'_>,
    ) -> Result<Option<BindingType>> {
        let declaration = &self.specialization.templates[function.template];
        let ty = match function.result {
            crate::engine::InstanceResult::Value(ty) => ty,
            crate::engine::InstanceResult::ErasedFunction => Ty::VOID,
            crate::engine::InstanceResult::Source => declaration.result,
        };
        self.solved_result(ty, declaration.is_async)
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
        if let TyKind::Generic { base, args } = self.types.source.kind(ty)
            && base.get(ctx) == crate::hir_compat::PLAIN
            && let &[inner] = self.types.source.ty_slice(args)
        {
            let view = View {
                plain: true,
                ..self.types.view
            };
            return self.project_view(ctx, inner, visiting, view);
        }
        let facts = self.specialization;
        let promise = |this: &mut Self, inner, visiting: &mut Vec<LocId>| -> Result<TypeHandle> {
            let inner = if inner == Ty::BOTTOM { Ty::VOID } else { inner };
            Ok(PromiseType::get(ctx, this.project_type(ctx, inner, visiting)?.carrier).into())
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
        let source = &self.types.source;
        let kind = source.kind(ty);
        let kind = match source.object_layout(ty) {
            Some(loc) if facts.objects.contains(loc.index()) => source.kind(facts.locations[loc]),
            Some(loc) => TyKind::Cell {
                loc,
                kind: CellKind::Array,
            },
            None => kind,
        };
        if let Some(loc) = facts.declared.get(ty).copied().flatten()
            && !facts.objects.contains(loc.index())
            && !matches!(kind, TyKind::Tuple(_) | TyKind::Cell { .. })
            && !visiting.contains(&loc)
        {
            visiting.push(loc);
            let carrier = dict(self, facts.locations[loc], visiting)?;
            visiting.pop();
            return Ok(BindingType::plain(carrier));
        }
        let carrier = match kind {
            TyKind::Open | TyKind::Bottom => return Err(missing_type_annotation()),
            TyKind::Never => perry_mir::NeverType::get(ctx).into(),
            TyKind::Void => perry_mir::void_type(ctx),
            TyKind::Null => OptionalType::get_with(
                ctx,
                perry_mir::NeverType::get(ctx).into(),
                perry_mir::Absence::Null,
            )
            .into(),
            TyKind::BoxedReason => {
                return Err(perry_wit_diagnostics::Diagnostic::internal(
                    "an exception reason summary reached a value layout",
                ));
            }
            TyKind::Symbol
            | TyKind::ClassConstructor(_)
            | TyKind::Signature { .. }
            | TyKind::Dynamic => perry_mir::JsonType::get(ctx).into(),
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
            TyKind::Named(id) | TyKind::Generic { base: id, .. }
                if matches!(id.get(ctx).as_str(), "WeakMap" | "WeakSet")
                    && self.decls.symbol(id).is_none() =>
            {
                perry_mir::WeakCollectionType::get(ctx).into()
            }
            TyKind::TypeVar(id) => bail_diag!(
                codes::UNSUPPORTED_TYPE,
                "type TypeVar({:?}) is not supported yet",
                id.get(ctx)
            ),
            TyKind::Named(id) => {
                if let Some(domain) = self.decls.integer_spec(ctx, id) {
                    return Ok(BindingType::integer(
                        ctx,
                        perry_mir::integer_type(ctx, domain),
                    ));
                }
                self.named(ctx, id)?
            }
            TyKind::ClassInst(id) => self.named(
                ctx,
                TypeName::new(ctx, facts.bodies.classes[id].name.to_owned()),
            )?,
            TyKind::Array(elem) => {
                ArrayType::get(ctx, self.project_type(ctx, elem, visiting)?.carrier).into()
            }
            TyKind::Promise(inner, _) => promise(self, inner, visiting)?,
            TyKind::Tuple(span) => {
                let elements = self.types.source.ty_slice(span).to_vec();
                let fields = elements
                    .into_iter()
                    .map(|elem| Ok(self.project_type(ctx, elem, visiting)?.expected_type(ctx)))
                    .collect::<Result<Vec<_>>>()?;
                self.positional_record(ctx, RecordKind::Tuple, fields)?
                    .into()
            }
            TyKind::Object { props, index: None } if self.types.stored_layout(props).is_some() => {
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
                    return Err(missing_type_annotation());
                }
                visiting.push(loc);
                let elem = facts.locations[loc];
                let carrier = match kind {
                    CellKind::Array => {
                        ArrayType::get(ctx, self.project_type(ctx, elem, visiting)?.carrier).into()
                    }
                    CellKind::Promise => promise(self, elem, visiting)?,
                };
                visiting.pop();
                carrier
            }
            TyKind::Union(_) if let Some(callable) = self.callable_type(ctx, ty)? => callable,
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
            _ => match kind.direct() {
                Some(Kind::Number) => FP64Type::get(ctx).into(),
                Some(Kind::BigInt) => perry_mir::BigIntType::get(ctx).into(),
                Some(Kind::String) => StringType::get(ctx).into(),
                Some(Kind::Boolean) => IntegerType::get(ctx, 1, Signedness::Signless).into(),
                Some(Kind::Callable) => self.callable_type(ctx, ty)?.ok_or_else(|| {
                    perry_wit_diagnostics::Diagnostic::internal("missing function value layout")
                })?,
                _ => perry_wit_diagnostics::bail_internal!("missing value layout"),
            },
        };
        let carrier = if self.types.view.input
            && perry_mir::absence(ctx, carrier)
                .is_some_and(|states| states.admits(perry_mir::Absent::Null))
        {
            super::super::coerce::admitting(ctx, carrier, perry_mir::Absence::Undefined)
        } else if self.types.view.input && carrier.deref(ctx).is::<perry_mir::BytesType>() {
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
        view: View,
    ) -> Result<BindingType> {
        let previous = std::mem::replace(&mut self.types.view, view);
        let binding = self.project_type(ctx, ty, visiting);
        self.types.view = previous;
        binding
    }
}
